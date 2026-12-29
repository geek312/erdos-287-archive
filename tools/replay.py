"""Compare archived declaration output and replay selected modules in Lean 4.33.1.
Run after building both historical roots and Paper287. Pass --history-only
to skip the direct paper lemmas. No original recordings are overwritten.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
import threading
output_lock = threading.Lock()

def log(*parts):
    with output_lock:
        print(*parts, flush=True)

from pathlib import Path
import re
import subprocess

os.chdir(Path(__file__).resolve().parents[1])
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--jobs', type=int, default=3, choices=range(1,17))
parser.add_argument('--history-only', action='store_true')
parser.add_argument('--ladder', action='store_true', help='Requires a separate ladder build')
args = parser.parse_args()

def run(*cmd):
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(p.stdout.decode(errors='replace')[-2500:])
    return p.stdout

if b'version 4.33.1,' not in run('lean','--version'):
    raise SystemExit('Use the pinned Lean 4.33.1 environment.')
os.environ['LEAN_PATH'] = run('lake','env','printenv','LEAN_PATH').decode().strip()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}

def compare(probe):
    raw = run('lean','-s65536','-j2',str(probe))
    name = probe.stem
    sig = name.removesuffix('Audit').removesuffix('Exports')
    file = probe.with_name(sig+('Types.txt' if name.endswith('Audit') else 'ExportTypes.txt'))
    if raw != file.read_bytes():
        raise SystemExit(f'Printed signature mismatch for {probe}.')
    ax = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", raw.decode())
    pure = raw.count(b'does not depend on any axioms')
    count = int(pure)+len(ax)
    union = {a.strip() for items in ax for a in items.split(',') if a.strip()}
    if not count or count != probe.read_text().count('#print axioms ') or not union <= allowed:
        raise SystemExit(f'Axiom coverage mismatch for {probe}: {union} ({count}).')
    log('PASS signatures', name, count)
    return count

def check_module(m):
    raw = run('leanchecker','--verbose',m).decode().strip()
    if raw != 'replaying '+m:
        raise SystemExit(f'Unexpected replay result for {m}: {raw[:350]}')
    log('PASS kernel',m)

probes=sorted(Path('audit').glob('*Exports.lean')) + [Path('audit/Scheme24Audit.lean')]
modules=['Erdos287.Scheme2ParityLock','Erdos287.Scheme3EnvelopeAndPrimePowers',
         'Erdos287.Scheme17MITM10e9','verification.Scheme13GroupGram',
         'Erdos287.Scheme24CrtBound','Erdos287PrimeTheory.Scheme24UnconditionalMain']
if not args.history_only:
    probes.append(Path('audit/Paper287Audit.lean'))
    modules.append('Paper287.Finite')
if args.ladder:
    probes.append(Path('audit/LongCutsAudit.lean'))
    modules.extend(['verification.ladder.LongChain','verification.ladder.LongCuts'])
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    counts=list(pool.map(compare,probes))
    list(pool.map(check_module,modules))
print('PASS',len(probes),'inventories,',sum(counts),'entries,',len(modules),'module replays')
