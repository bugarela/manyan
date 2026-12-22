"""ref's parser against SANY's own: each case of tests/lint/sany with an
expected .out, read by `ref print`, must be read where SANY parses it and
not read where SANY does not (an .out of PARSE ERROR, or an error of a USE
or HIDE), but for those
tests/ref/sany_differs lists, each with why. A listed case that agrees
now fails too: the list says only what is so.

    python3 tests/ref_sany.py REF [--write]

--write rewrites the list's cases, keeping the reasons it has."""
import concurrent.futures, os, subprocess, sys

ref = os.path.abspath(sys.argv[1])
root = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lint', 'sany')
listed = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ref', 'sany_differs')

USE_HIDE = ('The only expression allowed as a fact in a HIDE', 'Empty USE or HIDE statement',
            'A USE or HIDE may not appear within a recursive definition section')

cases = []
for d, _, fs in os.walk(root):
    for f in sorted(fs):
        if f.endswith('.tla') and os.path.exists(os.path.join(d, f[:-4] + '.out')):
            cases.append(os.path.relpath(os.path.join(d, f), root))
cases.sort()

# a file of megabytes (test-model/Bug156/TE.tla) takes ref a minute to print back
cases = [f for f in cases if os.path.getsize(os.path.join(root, f)) < 500_000]

def unreadOf(batch):
    p = subprocess.run([ref, 'print'] + batch, cwd=root, capture_output=True, text=True)
    out = {}
    for line in p.stderr.splitlines():
        f, sep, why = line.partition(': not read: ')
        if sep:
            out[f] = why
    return out

unread = {}
with concurrent.futures.ThreadPoolExecutor(2) as ex:
    for u in ex.map(unreadOf, [cases[i:i + 200] for i in range(0, len(cases), 200)]):
        unread.update(u)

differ = {}
for f in cases:
    exp = open(os.path.join(root, f[:-4] + '.out'), errors='replace').read()
    # of what SANY rejects after parsing, its USE and HIDE errors are ref's too
    sany = not exp.startswith('PARSE ERROR') and not any(why in exp for why in USE_HIDE)
    if sany != (f not in unread):
        differ[f] = ('ref does not read: ' + unread[f]) if sany else 'ref reads it'

reasons = {}
if os.path.exists(listed):
    for line in open(listed):
        if line.strip() and not line.startswith('#'):
            f, _, why = line.rstrip('\n').partition('\t')
            reasons[f] = why

if '--write' in sys.argv:
    with open(listed, 'w') as out:
        out.write('# Cases of tests/lint/sany where ref and SANY differ on parsing (tests/ref_sany.py)\n')
        for f in sorted(differ):
            out.write(f'{f}\t{reasons.get(f, "?")}\n')
    sys.exit(0)

new = sorted(set(differ) - set(reasons))
stale = sorted(set(reasons) - set(differ))
for f in new:
    print(f'DIFFERS {f}: {differ[f]}')
for f in stale:
    print(f'AGREES NOW {f}: drop it from tests/ref/sany_differs')
print(f'{len(cases) - len(differ)}/{len(cases)} SANY parse cases agree; {len(differ)} listed differ'
      if not new and not stale else f'{len(new)} new differences, {len(stale)} stale')
sys.exit(1 if new or stale else 0)
