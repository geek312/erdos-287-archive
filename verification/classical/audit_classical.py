'''Rebuild a finite interval statement in the pinned Lean 4.35 checkout.
Requires the independent project and its pinned mathlib. The directory named
by --work is a separate build tree. No sources are inserted into that checkout.
See README.md for the commands. Python 3.12 or later.'''
from pathlib import Path
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import argparse, os, re, json, sys, subprocess, time, hashlib

assert __debug__ and sys.version_info >= (3,12)
here=Path(__file__).resolve().parent
project=here.parents[1]
revision='5c8d4de04cfcc78f4fe458a526186930c3f3a6ef'
fingerprint='61b6ed1f86da0be049efdd86e3d9a8cf57eb4eca84725d233975574084f215f9'
ap=argparse.ArgumentParser()
ap.add_argument('--upstream',type=Path,required=True)
ap.add_argument('--work',type=Path,required=True)
ap.add_argument('--jobs',type=int,default=4)
ap.add_argument('--mode',choices=('prepare','lower','application','rows','replay','full'),default='full')
ap.add_argument('--resume',action='store_true',help='Reuse verified build and replay records in a development tree')
ap.add_argument('--limit',type=int,help='In rows mode replay at most this many outstanding row modules')
args=ap.parse_args()
up=args.upstream.resolve(strict=True)
work=args.work.resolve()
assert up!=work and up not in work.parents and project!=work and work not in project.parents
assert 1<=args.jobs<=32
hashstr=lambda b:hashlib.sha256(b).hexdigest()
digest=lambda p:hashstr(p.read_bytes())
def catalog(files):
    return hashstr(''.join(n+'\0'+files[n]+'\n' for n in sorted(files)).encode())

def check_up():
    files={}
    for root,ds,fs in os.walk(up):
        ds[:]=[d for d in ds if d not in ('.lake','.git')]
        for n in fs:
            if n.endswith(('.lean','.toml','lake-manifest.json','lean-toolchain')):
                p=Path(root)/n
                files[p.relative_to(up).as_posix()]=digest(p)
    assert len(files)==4546 and catalog(files)==fingerprint,(len(files),catalog(files))
    assert (up/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.35.0'
    print('PASS external source pin',revision,len(files),flush=True)
check_up()
work.mkdir(parents=True,exist_ok=True)
assert not any(work.iterdir()) or (work/'revision').read_text().strip()==revision
(work/'revision').write_text(revision+'\n')
out=work/'lib'
logs=work/'logs'
logs.mkdir(exist_ok=True)
src=work/'src'
for x in [out,src]:x.mkdir(exist_ok=True)
local_inputs={}
changes={}
generated={}
parents={}
def original(mod):
    p=Path(*mod.split('.')).with_suffix('.lean')
    if mod.startswith('Erdos287GapTheory.'):p=Path('erdos287-gap-theory')/p
    local_inputs[p.as_posix()]=digest(project/p)
    return (project/p).read_text(encoding='utf-8-sig')

def part(text,a,b):
    assert text.count(a)==1 and text.count(b)==1,(a,b)
    return text[text.index(a):text.index(b)].strip()+'\n'

def source(mod):
    if mod=='Local':
        t=original('Erdos287')
        return ('import Erdos287.Scheme9PrimePowerChain\nimport Erdos287.Scheme9Terminal\n'
          +part(t,'namespace Erdos287\n\nopen Finset Erdos287GapTheory','/-- Counting adjacent members')
          +'\n'+part(t,'/-- The complete 4172-row','/-- Either finite cutoff suffices, independently of the other parameter. -/\ntheorem gap_of_arity_or_max_2000')
          +'\nend Erdos287\n')
    if mod=='Quadratic':
        t=original('Erdos287.Scheme9GRHIsolatedScales')
        return ('import Erdos287.Scheme3EnvelopeAndPrimePowers\n'
          +'namespace Erdos287.Scheme9Isolation\nopen Finset\n'
          +part(t,'private theorem sum_recip_Ioc_lt_log','/-- An explicit first-term bound')
          +'\nend Erdos287.Scheme9Isolation\n')
    if mod in ['Common','Application']:
        t=here/(mod+'.lean')
        local_inputs[t.relative_to(project).as_posix()]=digest(t)
        return t.read_text()
    t=original(mod)
    if mod=='Erdos287.Scheme9PrimePowerChain':
        t=t.replace('import Erdos287.Scheme9RHMesh\n','')
    if mod=='Erdos287.Scheme9Terminal':
        t=t.replace('import Erdos287.Scheme9GRHIsolatedScales','import Quadratic')
    return t

def compatible(mod,s):
    # This list is intentionally explicit. No declaration is replaced by a premise.
    edits=[]
    # Keep the original if_pos/if_neg spellings in the inherited sources.
    for a,b in edits:
        assert a in s,(mod,a)
        s=s.replace(a,b)
    if edits:changes[mod]=edits
    return s

# Rename modules only. All declaration names and the mathematical
# content of the imported lower certificate are unchanged.
whole='Bridge287.'
unit=lambda mod:Path(*('Bridge287.'+mod).split('.'))
def emit(mod):
    if mod in generated:return
    deps=[]
    def remap(m):
        n=m.group(1)
        if n.startswith('Mathlib') or n in ('Erdos287.Problem','Erdos287.ClassicalDI.Main'):
            return m.group(0)
        if n.startswith(whole):n=n[len(whole):]
        deps.append(n)
        return 'import '+whole+n
    t=re.sub(r'^import ([\w.]+)',remap,compatible(mod,source(mod)),flags=re.M)
    assert not re.search(r'\b(axiom|admit|sorry|unsafe|opaque|native_decide|implemented_by|extern)\b',t),mod
    for d in deps:emit(d)
    p=(src/unit(mod)).with_suffix('.lean')
    p.parent.mkdir(exist_ok=True,parents=True)
    if not p.exists() or p.read_text()!=t:p.write_text(t)
    generated[mod]=digest(p)
    parents[mod]=deps
emit('Application')
source_data=dict(revision=revision,pin=fingerprint,inputs=local_inputs,generated=generated,
                 dependencies=parents,adjustments=changes)
(work/'sources.json').write_text(json.dumps(source_data,indent=2)+'\n')
print('PASS lower certificate preparation',len(local_inputs),len(generated),flush=True)
if args.mode=='prepare':sys.exit(0)

env=os.environ.copy()
for var in ('LEAN_PATH','LEAN_SRC_PATH'):env.pop(var,None)
env['LEAN_NUM_THREADS']='3'

def get(cmd,cwd=up):
    return subprocess.check_output(cmd,cwd=cwd,text=True,env=env).strip()
prefix=Path(get(['lake','env','lean','--print-prefix']))
lean=prefix/'bin/lean'
checker=prefix/'bin/leanchecker'
version=get([str(lean),'--version'])
assert re.search(r'4\.35\.0\b',version),version
paths=get(['lake','env','printenv','LEAN_PATH'])
env['LEAN_PATH']=os.pathsep.join([str(out),*(str((up/t).resolve()) for t in paths.split(os.pathsep) if t)])
for dep in json.loads((up/'lake-manifest.json').read_text())['packages']:
    if dep['type']!='git':continue
    d=up/'.lake/packages'/dep['name']
    assert get(['git','rev-parse','HEAD'],d)==dep['rev']
    assert not get(['git','status','--untracked-files=no','--porcelain'],d)
print('PASS compiler and dependencies',version,flush=True)
def run(mod,cmd,suffix):
    lf=logs/(mod+suffix+'.log')
    with lf.open('w') as w:
        cp=subprocess.run(cmd,env=env,cwd=src,stdout=w,stderr=subprocess.STDOUT)
    raw=lf.read_text(errors='replace')
    if cp.returncode or re.search(r'error:|PANIC|unreachable code|sorryAx|declaration uses .sorry.',raw):
        print('FAIL',mod,cp.returncode,raw[-2300:],flush=True)
        raise RuntimeError(mod)
    return raw
def obj(mod):return (out/unit(mod)).with_suffix('.olean')

def build(mod):
    target=obj(mod)
    p=unit(mod).with_suffix('.lean')
    target.parent.mkdir(parents=True,exist_ok=True)
    if args.resume and target.exists() and target.stat().st_mtime_ns>=max(
            (src/p).stat().st_mtime_ns,*(obj(n).stat().st_mtime_ns for n in parents[mod]),0):
        return
    raw=run(mod,[str(lean),'-j3','-s65536','-o',str(target),str(p)],'')
    if 'warning:' in raw:
        print('WARNING',mod,raw.count('warning:'),flush=True)
    assert target.exists()

# A development run can replay expensive Lucas blocks as soon as they
# have been built. A normal run re-elaborates and replays every module.
# Reuse is confined to the same compiler, pinned dependency graph,
# unchanged source and binary contents of each transitive project input.
checker_sha=digest(checker)
def replay_key(mod):
    dep={}
    def visit(n):
        if n in dep:return
        p=(src/unit(n)).with_suffix('.lean')
        assert digest(p)==generated[n],n
        dep[n]=[generated[n],digest(obj(n))]
        for d in parents[n]:visit(d)
    visit(mod)
    return dict(compiler=version,checker=checker_sha,upstream=fingerprint,inputs=dep)

def record(mod):
    return logs/(mod+'.replay.json')

def verified_before(mod,key):
    log=logs/(mod+'.kernel.log')
    return (args.resume and record(mod).is_file() and log.is_file()
            and json.loads(record(mod).read_text())==key
            and log.read_text().strip()=='replaying '+whole+mod)

def replay(mod):
    # In development a slow row can be replayed before the lower build
    # has finished. Serialize overlapping attempts on the same module.
    if args.resume and sys.platform.startswith("linux"):
        import fcntl
        with (logs/(mod+'.lock')).open("a") as lock:
            fcntl.flock(lock,fcntl.LOCK_EX)
            return replay_module(mod)
    return replay_module(mod)

def replay_module(mod):
    target=whole+mod
    key=replay_key(mod)
    if verified_before(mod,key):
        print('PASS retained kernel record',mod,flush=True)
        return 'replaying '+target
    before=time.monotonic()
    raw=run(mod,[str(checker),'--verbose',target],'.kernel')
    assert raw.strip()=='replaying '+target,raw[-520:]
    assert key==replay_key(mod),mod
    rec=record(mod)
    tmp=rec.with_suffix('.tmp')
    tmp.write_text(json.dumps(key,indent=2)+chr(10))
    tmp.replace(rec)
    print('PASS kernel',mod,int(time.monotonic()-before),'seconds',flush=True)
    return raw.strip()

def build_seconds(mod):
    return obj(mod).stat().st_mtime-(logs/(mod+'.log')).stat().st_mtime

if args.mode=='rows':
    rows=[n for n in parents if n.startswith('Erdos287.PowerRows.')
          and obj(n).is_file() and not verified_before(n,replay_key(n))]
    rows.sort(key=build_seconds,reverse=True)
    if args.limit is not None:
        assert args.limit>0
        rows=rows[:args.limit]
    print('Development replay of',len(rows),'row modules',rows[:3],flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(replay,rows))
    print('PASS development rows',len(rows),flush=True)
    sys.exit(0)
assert args.limit is None
selected=[n for n in parents if n!='Application' or args.mode!='lower']
if args.mode=='application':selected=['Application']
def stages():
    done=set(parents)-set(selected)
    while len(done)<len(parents):
        current=sorted(n for n in selected if n not in done and set(parents[n])<=done)
        assert current,sorted(set(parents)-done)[:3]
        yield current
        done.update(current)

start=time.monotonic()
if args.mode in ['full','lower','application']:
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for stage in stages():
            list(pool.map(build,stage))
            print('PASS modules',len(stage),stage[0],stage[-1],flush=True)
    print('PASS build',len(selected),int(time.monotonic()-start),'seconds',flush=True)

if args.mode in ['replay','full']:
    reports=['Erdos287.erdos_287_large','Erdos287.ClassicalDI.erdos_287_large',
       'Erdos287.ClassicalDI.blockSize_eq','Erdos287.IsExceptionalSet.certified_cutoffs_2000',
       'Erdos287.ordered_cutoffs_2000']
    for name in ['Common','Application']:
        t=(here/(name+'.lean')).read_text()
        reports.extend('Erdos287.FiniteCriterion.'+n for n in re.findall(
            r'^(?:theorem|instance|def) (\w+)',t,re.M))
    code='import Bridge287.Application\nset_option pp.fullNames true\n'
    for n in ['Erdos287.max_gap','Erdos287.OriginalStatement','Erdos287.StatementFrom',
             'Erdos287.ClassicalDI.M0','Erdos287.ClassicalDI.sieveDimension',
             'Erdos287.ClassicalDI.groupCount','Erdos287.ClassicalDI.blockSize',
             'Erdos287.IsExceptionalSet','Erdos287GapTheory.Exceptional',
             'Erdos287.FiniteCriterion.candidate','Erdos287.FiniteCriterion.survivors']:
        code+='#print '+n+'\n'
    for n in reports:code+='#check @'+n+'\n#print axioms '+n+'\n'
    (src/'Audit.lean').write_text(code)
    audit=run('Audit',[str(lean),'-j3','-s65536','Audit.lean'],'')
    assert 'warning:' not in audit
    axioms=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",audit)
    pure=re.findall(r"'([^']+)' does not depend on any axioms",audit)
    assert sorted(pure+[n for n,_ in axioms])==sorted(reports)
    union=sorted({a.strip() for n,ls in axioms for a in ls.split(',')})
    assert union==['Classical.choice','Quot.sound','propext'],union
    warn={n:(logs/(n+'.log')).read_text().count('warning:') for n in selected}
    assert not warn['Application'] and not warn['Common'],warn
    print('PASS printed signatures and axiom closure',len(reports),union,flush=True)
    before={(m,digest(obj(m))) for m in selected}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        sequence=sorted(selected,key=build_seconds,reverse=True)
        replayed=dict(zip(sequence,pool.map(replay,sequence)))
        kernels={n:replayed[n] for n in selected}
    print('PASS individual kernel replay',len(kernels),flush=True)
    assert before=={(m,digest(obj(m))) for m in selected}
    assert all(digest((src/unit(m)).with_suffix('.lean'))==sha for m,sha in generated.items())
    assert all(digest(project/f)==sha for f,sha in local_inputs.items())
    data={'status':'PASS','upstream':revision,'source_pin':fingerprint,'toolchain':version,
          'receipt_sha256':digest(logs/'Audit.log'),'sources_sha256':digest(work/'sources.json'),
          'audit_script':digest(here/'audit_classical.py'),'checked':reports,'axioms':union,
          'kernel_modules':len(kernels),'kernels':kernels,
          'warnings':{k:v for k,v in warn.items() if v}}
    check_up()
    (work/'bridge.json').write_text(json.dumps(data,indent=2)+'\n')
    print('PASS declarations',len(reports),union,flush=True)
    print('PASS exact interval and finite equivalence',flush=True)
