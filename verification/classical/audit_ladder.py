"""Replay the extended Lucas ladder and its finite criterion in Lean 4.35.

First run audit_classical.py in the same 4.35 environment. With a fresh
--work directory, invoke this file from any directory with Python 3.12
and a 64 MiB stack. Supply --upstream and --bridge (the baseline work
directory) and --work. --jobs controls the number of parallel blocks.
No edits are made to the upstream or baseline projects. Generated
sources differ only in import paths. Every block and theorem is checked
by the compiler, a kernel replay, and the final signature and axiom audit.

For concurrent production only, --stream waits for generated source
files and the baseline interface. --resume may reuse identical blocks
already rebuilt and replayed in this work directory after interruption.
Both modes recheck all sources against the final sorted certificates.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

assert __debug__ and sys.version_info >= (3, 12)
sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
root = here.parents[1]
ladder = here.parent / 'ladder'
sys.path.insert(0, str(ladder))
import generate

ap = argparse.ArgumentParser(description=__doc__)
for n in ['upstream', 'bridge', 'work']:
    ap.add_argument('--' + n, type=Path, required=True)
ap.add_argument('--jobs', type=int, default=3)
ap.add_argument('--stream', action='store_true')
ap.add_argument('--resume', action='store_true')
args = ap.parse_args()
assert 1 <= args.jobs <= 16
up = args.upstream.resolve(strict=True)
bridge = args.bridge.resolve(strict=True)
work = args.work.resolve()
for p in (up, bridge, root):
    assert p != work and p not in work.parents and work not in p.parents
src, lib, logs = (work / f for f in ('src', 'lib', 'logs'))
app = 'Application3011'
blocks = [generate.module(i) for i, _ in generate.parts()]
assert len(blocks) == 148 and generate.n == 2362
modules = ['LongTest', *blocks, 'LongSound', 'LongChain', 'LongCuts', app]
revision = '5c8d4de04cfcc78f4fe458a526186930c3f3a6ef'
fingerprint = '61b6ed1f86da0be049efdd86e3d9a8cf57eb4eca84725d233975574084f215f9'
assert (bridge / 'revision').read_text().strip() == revision
if not args.resume:
    assert not work.exists() or not any(work.iterdir()), 'Use a new --work directory'
for d in [src / 'Ladder287', lib / 'Ladder287', logs]:
    d.mkdir(parents=True, exist_ok=True)
start = time.monotonic()
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
fixed = {f: digest(f) for f in (Path(__file__).resolve(), ladder/'generate.py',
    ladder/'LongTest.lean', ladder/'LongSound.lean', ladder/'LongCuts.lean',
    here/(app+'.lean'), up/'lake-manifest.json', up/'lean-toolchain')}
assert (up/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.35.0'
env = os.environ.copy()
for key in ['LEAN_PATH', 'LEAN_SRC_PATH']:
    env.pop(key, None)
env['LEAN_NUM_THREADS'] = '2'
def capture(cmd):
    return subprocess.check_output(cmd, cwd=up, env=env, text=True).strip()

prefix = Path(capture(['lake', 'env', 'lean', '--print-prefix']))
lean = str(prefix / 'bin' / 'lean')
checker = str(prefix / 'bin' / 'leanchecker')
version = capture([lean, '--version'])
assert re.search(r'4\.35\.0\b', version)
paths = capture(['lake', 'env', 'printenv', 'LEAN_PATH']).split(os.pathsep)
env['LEAN_PATH'] = os.pathsep.join([str(lib), str(bridge / 'lib'),
    *(str((up/p).resolve()) for p in paths if p)])
print('PASS compiler', version, flush=True)

def check_pins():
    for p, h in fixed.items():
        assert digest(p) == h, p
    for dep in json.loads((up/'lake-manifest.json').read_text())['packages']:
        if dep['type'] != 'git':
            continue
        cmd = ['git', '-C', str(up/'.lake/packages'/dep['name'])]
        assert capture(cmd+['rev-parse', 'HEAD']) == dep['rev']
        assert not capture(cmd+['status', '--untracked-files=no', '--porcelain'])
    files = {}
    for parent, dirs, names in os.walk(up):
        dirs[:] = [d for d in dirs if d not in ('.lake', '.git')]
        for n in names:
            if n.endswith(('.lean', '.toml', 'lake-manifest.json', 'lean-toolchain')):
                f = Path(parent) / n
                files[f.relative_to(up).as_posix()] = digest(f)
    catalog = ''.join(n+'\0'+files[n]+'\n' for n in sorted(files)).encode()
    assert len(files) == 4546 and hashlib.sha256(catalog).hexdigest() == fingerprint
    print('PASS source and dependency pins', revision, flush=True)
check_pins()

def wait_for(check, what):
    if check():
        return
    assert args.stream, 'Missing ' + what
    print('WAIT', what, flush=True)
    while not check():
        if time.monotonic() - start > 12*3600:
            raise TimeoutError(what)
        time.sleep(20)

# Record the exact baseline modules used, before and after this build.
basis = {}
def stage_base(name):
    manifest = json.loads((bridge/'sources.json').read_text())
    assert manifest['revision'] == revision and manifest['pin'] == fingerprint
    def visit(n):
        if n in basis:
            return
        for sub in manifest['dependencies'][n]:
            visit(sub)
        base = Path('Bridge287', *n.split('.'))
        sf = (bridge/'src'/base).with_suffix('.lean')
        of = (bridge/'lib'/base).with_suffix('.olean')
        wait_for(lambda: of.is_file() and of.stat().st_size > 0, str(of))
        sh = digest(sf)
        assert manifest['generated'][n] == sh, n
        basis[n] = (sh, digest(of))
    visit(name)

def verify_base():
    old = dict(basis)
    basis.clear()
    stage_base('Application')
    assert old == basis
    manifest = json.loads((bridge/'sources.json').read_text())
    for n, sha in manifest['inputs'].items():
        assert digest(root/n) == sha, n
    assert set(basis) == set(manifest['generated'])
    return digest(bridge/'sources.json')

def original(m):
    return (here if m == app else ladder) / (m+'.lean')

def source(m):
    return src/'Ladder287'/(m+'.lean')

def obj(m):
    return lib/'Ladder287'/(m+'.olean')

def renamed(m):
    # All changes are import-prefix replacements. The last module is hand-written.
    code = original(m).read_text()
    assert not re.search(r'\b(axiom|admit|sorry|unsafe|opaque|native_decide|implemented_by|extern)\b',code)
    assert not re.search(r'#eval|run_tac|set_option\s+linter', code)
    imports = re.findall(r'^import (.+)$', code, re.M)
    if m == app:
        assert imports == ['Bridge287.Application', 'Ladder287.LongCuts']
        return code
    mapper = {'Erdos287':'Bridge287.Local', 'Erdos287.PowerTest':'Bridge287.Erdos287.PowerTest',
        'Erdos287.PowerRange':'Bridge287.Erdos287.PowerRange'}
    for sub in ['LongTest','LongSound',*blocks,'LongChain']:
        mapper['verification.ladder.'+sub] = 'Ladder287.'+sub
    if m == 'LongTest':
        assert imports == ['Erdos287.PowerTest']
    elif m in blocks:
        assert imports == ['verification.ladder.LongTest']
    elif m == 'LongSound':
        assert imports == ['verification.ladder.LongTest', 'Erdos287.PowerRange']
    elif m == 'LongChain':
        assert imports == ['verification.ladder.'+s for s in ['LongSound',*blocks]]
    elif m == 'LongCuts':
        assert imports == ['verification.ladder.LongChain','Erdos287']
    else:
        raise AssertionError(m)
    return re.sub(r'^import (.+)$', lambda a: 'import '+mapper[a.group(1)], code, flags=re.M)

def declarations(m):
    code = original(m).read_text()
    decl = re.findall(r"^(abbrev|def|theorem) ([\w.']+)",code,re.M)
    all_decl = re.findall(r"^\s*(?:(?:private|protected|noncomputable|local) )?"
        r"(theorem|lemma|def|abbrev|structure|instance|class|inductive) ([\w.']+)", code,re.M)
    assert decl and decl == all_decl, m
    if m in blocks:
        assert decl == [('def','rows'+m),('theorem','test'+m)], m
    return decl

def run(label, cmd):
    before = time.monotonic()
    ret = subprocess.run(cmd, cwd=src, env=env, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, errors='replace')
    (logs/(label+'.log')).write_text(ret.stdout)
    assert ret.returncode == 0 and not re.search(
        r'warning:|error:|PANIC|sorryAx|unreachable code',ret.stdout), (label, ret.returncode, ret.stdout[-1400:])
    return ret.stdout, int(time.monotonic()-before)

def execute(m):
    input_digest = digest(original(m))
    decl = declarations(m)
    body = renamed(m)
    path = source(m)
    path.write_text(body)
    assert input_digest == digest(original(m))
    key = dict(input=input_digest,source=digest(path),toolchain=version)
    if m in blocks or m == 'LongTest':
        key['power_test'] = {n:list(basis[n]) for n in ('Erdos287.PowerTest','Erdos287_Prime_Certificate')}
        if m in blocks:
            key['long_test'] = digest(obj('LongTest'))
    rec = logs/(m+'.json')
    unit = 'Ladder287.'+m
    target = 'replaying '+unit
    if args.resume and (m in blocks or m == 'LongTest') and rec.exists() and obj(m).exists():
        previous = json.loads(rec.read_text())
        if (previous['inputs'] == key and previous['object'] == digest(obj(m))
                and previous['kernel'] == target and (logs/(m+'.kernel.log')).read_text().strip()==target
                and not (logs/(m+'.log')).read_text().strip()):
            return previous
    text, t1 = run(m,[lean,'-j2','-s65536','-o',str(obj(m)),str(path.relative_to(src))])
    assert not text.strip(), m
    oh = digest(obj(m))
    replay, t2 = run(m+'.kernel',[checker,'--verbose',unit])
    assert replay.strip() == target and oh == digest(obj(m)), (m, replay[-480:])
    data = dict(inputs=key,object=oh,kernel=target)
    temp = rec.with_suffix('.tmp')
    temp.write_text(json.dumps(data, indent=2)+'\n')
    temp.replace(rec)
    print('PASS',m,'build',t1,'replay',t2,'declarations',len(decl), flush=True)
    return data

def check_ladder():
    # Recreate every block and the actual chain text from the ordered TSV.
    p = ladder/'witnesses.tsv'
    rows = generate.read(p)
    assert sorted(rows)==list(range(generate.n))
    assert p.read_text()==''.join('\t'.join(map(str,(i,*rows[i])))+'\n' for i in range(generate.n))
    expected = list(generate.generated(rows))
    assert [f for f,_ in expected] == [m+'.lean' for m in blocks+['LongChain']]
    assert {p.stem for p in ladder.glob('B*.lean')} == set(blocks)
    for f, body in expected:
        assert (ladder/f).read_text() == body, f
    return digest(p)

if not args.stream:
    sample_digest = check_ladder()
    stage_base('Application')
else:
    sample_digest = None
    stage_base('Erdos287.PowerTest')

records = {'LongTest':execute('LongTest')}
remaining = list(blocks)
outstanding = {}
def ready(m):
    return original(m).exists() and original(m).read_text().rstrip().endswith('end Erdos287.LongPower')

with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while remaining or outstanding:
        for u in remaining[:]:
            if len(outstanding) == args.jobs:
                break
            if ready(u):
                outstanding[pool.submit(execute,u)] = u
                remaining.remove(u)
        if outstanding:
            done, _ = wait(outstanding, timeout=30, return_when=FIRST_COMPLETED)
            for f in done:
                records[outstanding.pop(f)] = f.result()
        elif remaining:
            wait_for(lambda:any(ready(m) for m in remaining),'next generated block, starting with '+remaining[0])
print('PASS compiled and replayed', len(blocks),'blocks',flush=True)
stage_base('Erdos287.PowerRange')
records['LongSound'] = execute('LongSound')
wait_for(lambda:ready('LongChain') and (ladder/'witnesses.tsv').exists(),'complete ladder')
witness_digest = check_ladder()
assert sample_digest is None or sample_digest == witness_digest
records['LongChain'] = execute('LongChain')
stage_base('Local')
records['LongCuts'] = execute('LongCuts')
# Application is usable once the baseline's signatures have been emitted.
wait_for(lambda:(bridge/'logs/Audit.log').exists() and
    "Erdos287.FiniteCriterion.certified_iff' depends on axioms:" in
    (bridge/'logs/Audit.log').read_text(),'baseline signature record')
stage_base('Application')
records[app] = execute(app)
assert set(records) == set(modules)

decls = {m:declarations(m) for m in modules}
names = []
code = 'import Ladder287.Application3011\nset_option pp.fullNames true\n'
for m in modules:
    ns = 'Erdos287.FiniteCriterion.' if m==app else 'Erdos287.LongPower.'
    for kind, name in decls[m]:
        full = ns + name
        names.append(full)
        code += '#check @'+full+'\n#print axioms '+full+'\n'
        if kind != 'theorem' and m not in blocks:
            code += '#print '+full+'\n'
assert len(names)==len(set(names))
(src/'LadderAudit.lean').write_text(code)
raw,_ = run('LadderAudit',[lean,'-j2','-s65536','LadderAudit.lean'])
axioms = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw)
pure = re.findall(r"'([^']+)' does not depend on any axioms", raw)
assert sorted(pure+[n for n,_ in axioms])==sorted(names)
union = sorted({a.strip() for n,ls in axioms for a in ls.split(',')})
assert union == ['Classical.choice','Quot.sound','propext'], union
print('PASS signatures and axiom closure',len(names),union, flush=True)
for m, d in records.items():
    assert digest(original(m)) == d['inputs']['input']
    assert digest(source(m)) == d['inputs']['source']
    assert source(m).read_text() == renamed(m)
    assert d['object'] == digest(obj(m))
    assert d['kernel'] == (logs/(m+'.kernel.log')).read_text().strip()
    if m in blocks:
        assert d['inputs']['long_test'] == records['LongTest']['object']
assert witness_digest == check_ladder()
base_digest = verify_base()
check_pins()
result = dict(status='PASS',toolchain=version,upstream=revision,source_pin=fingerprint,
    bridge_sources_sha256=base_digest,bridge_modules=basis,
    audit_script=digest(Path(__file__).resolve()),generator=digest(ladder/'generate.py'),
    witnesses_sha256=witness_digest,witnesses=generate.n,blocks=len(blocks),modules=len(modules),
    signatures=len(names),declarations=decls,axioms=union,
    theorems=sum(t=='theorem' for ds in decls.values() for t,_ in ds),
    kernel={n:records[n] for n in modules},
    receipt_sha256=digest(logs/'LadderAudit.log'))
(work/'port3011.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS extended threshold, finite criterion and replay', int(time.monotonic()-start), flush=True)
