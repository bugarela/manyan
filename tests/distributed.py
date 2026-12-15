"""Run Manyan as a coordinator with a worker that joins it, for the test runners.

usage: distributed.py MANYAN [ARGS]

Runs `MANYAN -coordinator PORT ARGS` and `MANYAN -join localhost:PORT
-workers 2 -allow-io` on a free port, both in one environment, with every
level, however small, sent to the workers (MANYAN_DIST_LEVEL=1), and exits
as the coordinator does: its output must be a one-process run's.
"""
import os
import signal
import socket
import subprocess
import sys

manyan, args = sys.argv[1], sys.argv[2:]
with socket.socket() as s:
    s.bind(("127.0.0.1", 0))
    port = s.getsockname()[1]
env = dict(os.environ, MANYAN_DIST_LEVEL="1")
worker = subprocess.Popen([manyan, "-join", f"127.0.0.1:{port}", "-workers", "2", "-allow-io"], env=env, start_new_session=True,
                          stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
try:
    status = subprocess.call([manyan, "-coordinator", str(port)] + args, env=env)
finally:
    try:
        os.killpg(worker.pid, signal.SIGKILL)   # and the workers it forked
    except OSError:   # they have left: macOS says EPERM of a group of zombies
        pass
    worker.wait()
sys.exit(status)
