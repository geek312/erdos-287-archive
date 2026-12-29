"""Replay a variable-exponent Lucas ladder in the local Lean project.
Use --partial for development only. The full audit checks all generated
sources and compares every printed type to the released record.
For a production pass concurrent with witness generation, --stream accepts
one already generated block name per line followed by COMMIT and EOF.
It rechecks the complete source set against the final sorted TSV and checks
digests of all compiled inputs and objects. No cache is used in either full
audit mode. For ordinary reproduction, just use --jobs 4.
"""
import argparse,os,sys,re,subprocess,json,time,hashlib,tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import generate

assert __debug__ and sys.version_info>=(3,12)
here=Path(__file__).resolve().parent
root=here.parents[1]
os.chdir(root)
ap=argparse.ArgumentParser()
ap.add_argument('--jobs',type=int,default=4)
ap.add_argument('--partial',action='store_true')
ap.add_argument('--stream',action='store_true')
ap.add_argument('--resume',action='store_true')
ap.add_argument('--data',type=Path,default=here/'witnesses.tsv')
args=ap.parse_args()
assert 1<=args.jobs<=24
base=Path('verification/ladder')
out=Path('.lake/build/lib/lean/verification/ladder')
out.mkdir(parents=True,exist_ok=True)
checkdir=Path('tmp/s13/longpower')
checkdir.mkdir(parents=True,exist_ok=True)
digest=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
assert not args.stream or (not args.partial and not args.resume)
def verify_files():
    rows=generate.read(args.data)
    if not args.partial:
        assert not args.resume
        assert args.data.resolve()==here/'witnesses.tsv'
        assert len(rows)==generate.n
        assert args.data.read_text()==''.join('\t'.join(map(str,(i,*rows[i])))+'\n' for i in range(generate.n))
    for f,code in generate.generated(rows,args.partial):
        assert (base/f).read_text()==code,f
    blocks=[generate.module(i) for i,j in generate.parts() if (base/(generate.module(i)+'.lean')).exists()]
    assert set(f.stem for f in base.glob('B*.lean'))==set(blocks)
    if not args.partial:assert len(blocks)==len(generate.parts())
    return rows,blocks

if args.stream:
    blocks=[generate.module(i) for i,j in generate.parts()]
else:
    rows,blocks=verify_files()
source=lambda m:base/(m+'.lean')
obj=lambda m:out/(m+'.olean')
full=lambda m:'verification.ladder.'+m
modules=['LongTest','LongSound']+blocks+([] if args.partial else ['LongChain','LongCuts'])
def declaration(m):
    code=source(m).read_text()
    assert not re.search(r'\b(axiom|admit|sorry|native_decide|unsafe|opaque|implemented_by|extern)\b',code)
    assert not re.search(r'(#eval|run_tac|set_option\s+linter)',code)
    decl=re.findall(r'^(abbrev|theorem|def) ([\w.\']+)',code,re.M)
    assert decl and len(set(n for _,n in decl))==len(decl)
    assert re.findall(r'^\s*(?:(?:private|protected|noncomputable|local) )?(theorem|lemma|def|abbrev|structure|instance|class|inductive) ([\w.\']+)',code,re.M)==decl
    if m in blocks:assert decl==[('def','rows'+m),('theorem','test'+m)],m
    return decl

if args.stream:
    frozen_inputs=[Path('Erdos287.lean')]+[Path('Erdos287')/(n+'.lean') for n in
        ['PowerTest','PowerSound','PowerRange','Scheme9PrimePowerChain','Scheme9Terminal']]
    frozen_objects=[Path('.lake/build/lib/lean')/n.with_suffix('.olean') for n in frozen_inputs]
    guarded=frozen_inputs+frozen_objects+[base/f for f in
        ['search.py','witness.py','generate.py','check_ladder.py','LongTest.lean','LongSound.lean','LongCuts.lean']]
    initial={p:digest(p) for p in guarded}
else:
    declarations={m:declaration(m) for m in modules}

def get(cmd):
    return subprocess.check_output(cmd,text=True).strip()

paths=get(['lake','env','printenv','LEAN_PATH'])
prefix=Path(get(['lake','env','lean','--print-prefix']))
env=os.environ.copy()
env.update(LEAN_PATH=paths,LEAN_NUM_THREADS='2')
lean=[str(prefix/'bin/lean'),'-s65536','-j2']
version=get([lean[0],'--version'])
assert '4.33.1' in version
def run(name,cmd):
    log=checkdir/(name+'.log')
    t=time.monotonic()
    with log.open('w') as f:
        p=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,env=env)
    raw=log.read_text()
    if p.returncode or re.search(r"warning:|error:|PANIC|unreachable code|sorryAx|declaration uses .sorry.",raw):
        print('FAIL',name,p.returncode,raw[-1300:],flush=True)
        raise RuntimeError(name)
    return raw,int(time.monotonic()-t)
def execute(m):
    st=checkdir/(m+'.json')
    key={'source':digest(source(m)),'test':digest(source('LongTest')),'version':version}
    if args.stream:
        declaration(m)
        assert key['test']==initial[source('LongTest')]
    if args.resume and st.exists() and obj(m).exists() and m in blocks:
        rec=json.loads(st.read_text())
        if rec['inputs']==key and rec['object']==digest(obj(m)) and rec['replay']=='replaying '+full(m):
            return rec
    raw,t1=run(m,lean+['-o',str(obj(m)),str(source(m))])
    assert not raw.strip()
    if args.stream: compiled=digest(obj(m))
    raw,t2=run(m+'.kernel',[str(prefix/'bin/leanchecker'),'--verbose',full(m)])
    assert raw.strip()=='replaying '+full(m),raw[:300]
    rec={'inputs':key,'object':digest(obj(m)),'replay':raw.strip()}
    if args.stream:
        assert rec['object']==compiled and key['source']==digest(source(m)),m
    st.write_text(json.dumps(rec,indent=2)+'\n')
    print('PASS',m,'build',t1,'replay',t2,flush=True)
    return rec

start=time.monotonic()
results={'LongTest':execute('LongTest')}
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    if args.stream:
        futures={'LongSound':pool.submit(execute,'LongSound')}
        for line in sys.stdin:
            m=line.strip()
            if m=='COMMIT':
                assert sys.stdin.read()==''
                break
            assert m in blocks and m not in futures,m
            for f in futures.values():
                if f.done():f.result()
            futures[m]=pool.submit(execute,m)
        else:
            raise RuntimeError('Stream ended without COMMIT')
        assert set(futures)=={'LongSound',*blocks}
        rows,complete=verify_files()
        assert complete==blocks
        witness=digest(args.data)
        declarations={m:declaration(m) for m in modules}
        results.update({m:futures[m].result() for m in ['LongSound']+blocks})
    else:
        names=['LongSound']+blocks
        results.update(zip(names,pool.map(execute,names)))
print('PASS exact integer blocks',len(blocks),int(time.monotonic()-start),flush=True)
if args.partial:sys.exit(0)
for n in ['LongChain','LongCuts']:
    results[n]=execute(n)
assert set(results)==set(modules)
ns="Erdos287.LongPower."
cmd="import verification.ladder.LongCuts\nset_option pp.fullNames true\n"
allnames=[]
for m,decl in declarations.items():
    for tp,n in decl:
        name=ns+n
        cmd+='#check @'+name+'\n#print axioms '+name+'\n'
        if tp in ('abbrev','def') and m not in blocks: cmd+='#print '+name+'\n'
        allnames.append(name)
with tempfile.TemporaryDirectory(prefix='ladder-',dir=checkdir) as d:
    p=Path(d)/'Types.lean'
    p.write_text(cmd)
    raw,_=run('alltypes',lean+[str(p)])
outtype=base/'LadderTypes.txt'
if outtype.exists():assert outtype.read_text()==raw
else:outtype.write_text(raw)
axioms=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw)
pure=re.findall(r"'([^']+)' does not depend on any axioms",raw)
assert sorted(pure+[n for n,_ in axioms])==sorted(allnames)
union=sorted({a.strip() for n,ls in axioms for a in ls.split(',')})
assert union==['Classical.choice','Quot.sound','propext'],union
frozen=[Path('Erdos287.lean')]+[Path('Erdos287')/(n+'.lean') for n in
    ['PowerTest','PowerSound','PowerRange','Scheme9PrimePowerChain','Scheme9Terminal']]
files=frozen+[source(m) for m in modules]+[base/f for f in
    ['search.py','witness.py','generate.py','check_ladder.py','witnesses.tsv','LadderTypes.txt']]
data=dict(status='PASS',toolchain=version,rows=len(rows),blocks=len(blocks),
    max_exponent=max(s for s,_,_ in rows.values()),min_exponent=min(s for s,_,_ in rows.values()),
    max_bits=max((6*q**s+1).bit_length() for s,q,_ in rows.values()),
    min_bits=min((6*q**s+1).bit_length() for s,q,_ in rows.values()),
    modules=len(modules),declarations=declarations,axioms=union,signatures=len(allnames),
    theorems=sum(t=='theorem' for m in modules for t,_ in declarations[m]),
    kernel={m:r['replay'] for m,r in results.items()},
    hashes={str(p):digest(p) for p in files})
if args.stream:
    assert all(digest(p)==h for p,h in initial.items())
    assert digest(args.data)==witness
    assert (rows,blocks)==verify_files()
    for m,rec in results.items():
        assert digest(obj(m))==rec['object'],m
        assert digest(source(m))==rec['inputs']['source'],m
    print('PASS streamed cold build and input/object checks',len(results),flush=True)
(base/'LadderAudit.json').write_text(json.dumps(data,indent=2)+'\n')
print('PASS extended ladder and cutoff theorems',len(rows),len(allnames),union,flush=True)
