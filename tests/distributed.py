"""Run Manyan as a coordinator with a worker that joins it, for the test runners.

usage: distributed.py MANYAN [ARGS]

Runs `MANYAN -coordinator PORT ARGS` and `MANYAN -join localhost:PORT
-workers 2 -allow-io` on a free port, both in one environment, with every
level, however small, sent to the workers (MANYAN_DIST_LEVEL=1), and exits
as the coordinator does: its output must be a one-process run's. With
MANYAN_DIST_SERVED=FILE, the states the workers expanded are added to
FILE, a line each run: a coordinator that checked every model alone would
print the same.
"""
import os
import re
import signal
import socket
import subprocess
import sys
import tempfile

manyan, args = sys.argv[1], sys.argv[2:]
# A port of this process's own, below the ones the system gives out:
# a free one it gives out, released for the coordinator, may be given
# to another test's meanwhile, or to a connection's end.
with socket.socket() as s:
    try:
        s.bind(("127.0.0.1", 20000 + os.getpid() % 28000))
    except OSError:
        s.bind(("127.0.0.1", 0))
    port = s.getsockname()[1]
env = dict(os.environ, MANYAN_DIST_LEVEL="1")
with tempfile.TemporaryFile() as said:
    worker = subprocess.Popen([manyan, "-join", f"127.0.0.1:{port}", "-workers", "2", "-allow-io"], env=env,
                              start_new_session=True, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=said)
    try:
        status = subprocess.call([manyan, "-coordinator", str(port)] + args, env=env)
        worker.wait(0.5)   # they leave as the coordinator closes, saying what they did
    except subprocess.TimeoutExpired:
        pass
    finally:
        try:
            os.killpg(worker.pid, signal.SIGKILL)   # and the workers it forked
        except OSError:   # they have left: macOS says EPERM of a group of zombies
            pass
        worker.wait()
    said.seek(0)
    served = sum(int(n) for n in re.findall(rb"this worker expanded (\d+) states", said.read()))
if os.environ.get("MANYAN_DIST_SERVED"):
    with open(os.environ["MANYAN_DIST_SERVED"], "a") as log:
        log.write(f"{served}\n")
sys.exit(status)
