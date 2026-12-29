"""Rebuild the quantitative theorem with Peng's pinned external project.
Requires Python 3.12, Lean 4.35 and an already built upstream project.
Never alters the upstream sources. Run from any directory.
"""
from pathlib import Path
import argparse,os,json,re,sys,subprocess,time,hashlib
from concurrent.futures import ThreadPoolExecutor
assert __debug__ and sys.version_info >= (3,12)
here=Path(__file__).resolve().parent
root=here.parents[1]
ap=argparse.ArgumentParser()
ap.add_argument('--upstream',type=Path,required=True)
ap.add_argument('--work',type=Path,required=True)
ap.add_argument('--jobs',type=int,default=2)
ap.add_argument('--record',action='store_true',help='Create the reference report if absent')
args=ap.parse_args()
assert 1<=args.jobs<=8
up=args.upstream.resolve(strict=True)
work=args.work.resolve()
assert up!=work and up not in work.parents and root!=work and work not in root.parents
pin='5c8d4de04cfcc78f4fe458a526186930c3f3a6ef'
fingerprint='61b6ed1f86da0be049efdd86e3d9a8cf57eb4eca84725d233975574084f215f9'
sha=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
def check_up():
    f={}
    for directory,ds,fs in os.walk(up):
        ds[:]=[d for d in ds if d not in ('.lake','.git')]
        for fn in fs:
            if fn.endswith(('.lean','.toml','lake-manifest.json','lean-toolchain')):
                p=Path(directory)/fn
                f[p.relative_to(up).as_posix()]=sha(p)
    sig=hashlib.sha256(''.join(k+'\0'+f[k]+'\n' for k in sorted(f)).encode()).hexdigest()
    assert len(f)==4546 and sig==fingerprint,(len(f),sig)
    assert (up/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.35.0'
    print('PASS pinned external project',pin,len(f))
check_up()
env=os.environ.copy()
for key in ['LEAN_PATH','LEAN_SRC_PATH']:env.pop(key,None)
env['LEAN_NUM_THREADS']='3'
def get(cmd,wd=up):
    return subprocess.check_output(cmd,cwd=wd,env=env,text=True).strip()
for dep in json.loads((up/'lake-manifest.json').read_text())['packages']:
    if dep['type']!='git':continue
    d=up/'.lake/packages'/dep['name']
    assert get(['git','rev-parse','HEAD'],d)==dep['rev']
    assert not get(['git','status','--untracked-files=no','--porcelain'],d)
bin=Path(get(['lake','env','lean','--print-prefix']))/'bin'
lean=[str(bin/'lean'),'-s65536','-j3']
version=get([lean[0],'--version'])
assert re.search(r'4\.35\.0\b',version)
out=work/'lib'
log=work/'logs'
for d in [out/'Divisors287',log]:d.mkdir(parents=True,exist_ok=True)
groups=[['Survival','WeightMean','PositiveMass','FourRows','RootBox'],['Families','BoxSum','Incidence'],['SharpBox','Popular'],['Edge'],
        ['Budget'],['Normalization'],['SieveCount'],['Defects'],['Consequences','GapMass'],
        ['Supply','Growth'],['Results'],['Gaps']]
mods=sum(groups,[])
assert {f.stem for f in (here/'Divisors287').glob('*.lean')}==set(mods)
source=lambda n:Path('Divisors287')/(n+'.lean')
def inputs():
    return {str(p.relative_to(root)):sha(p) for p in [Path(__file__).resolve(),*(here/source(n) for n in mods)]}
before=inputs()
paths=get(['lake','env','printenv','LEAN_PATH'])
env['LEAN_PATH']=os.pathsep.join([str(out),*(str((up/p).resolve()) for p in paths.split(os.pathsep) if p)])
decls={}
cmd=['import Divisors287.Gaps','set_option pp.fullNames true']
for n in mods:
    code=(here/source(n)).read_text()
    assert not re.search(r'\b(axiom|admit|sorry|native_decide|unsafe|opaque|implemented_by|extern)\b|#eval|run_tac|set_option\s+linter',code),n
    ns,=re.findall(r'^namespace ([\w.]+)$',code,re.M)
    ds=re.findall(r"^(theorem|def)\s+([\w.']+)",code,re.M)
    assert ds and ds==re.findall(r"^\s*(?:(?:private|protected|noncomputable|local) )?(theorem|lemma|def|abbrev|structure|instance|class|inductive)\s+([\w.']+)",code,re.M)
    for tag,name in ds:
        full=ns+'.'+name
        assert full not in decls
        decls[full]=tag
        cmd.extend(['#check @'+full,'#print axioms '+full])
        if tag=='def':cmd.append('#print '+full)
    print('PASS source',n,len(ds))
def run(n,command):
    with (log/(n+'.log')).open('w') as w:
        cp=subprocess.run(command,cwd=here,env=env,stdout=w,stderr=subprocess.STDOUT)
    text=(log/(n+'.log')).read_text()
    assert not cp.returncode and not re.search(r'error[:(]|warning[:(]|sorryAx|PANIC',text),(n,text[-1000:])
    return text
def build(n):
    p=source(n)
    assert not run(n,lean+['-o',str(out/p.with_suffix('.olean')),str(p)]).strip()
    print('PASS compiled',n)
def replay(n):
    target='Divisors287.'+n
    text=run(n+'.kernel',[str(bin/'leanchecker'),'--verbose',target])
    assert text.strip()=='replaying '+target,text[-500:]
    print('PASS kernel',n)
    return text.strip()
started=time.monotonic()
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    for group in groups:list(pool.map(build,group))
    receipt=work/'Types.lean'
    receipt.write_text('\n'.join(cmd)+'\n')
    raw=run('Audit',lean+[str(receipt)])
    axioms=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw)
    pure=re.findall(r"'([^']+)' does not depend on any axioms",raw)
    assert sorted(pure+[n for n,_ in axioms])==sorted(decls)
    union=sorted({a.strip() for n,ls in axioms for a in ls.split(',')})
    assert union==['Classical.choice','Quot.sound','propext'],union
    print('PASS signatures and axioms',len(decls),union)
    kernels=dict(zip(mods,pool.map(replay,mods)))
assert before==inputs()
check_up()
def record(name,body):
    report=here/name
    if args.record and not report.exists():report.write_text(body)
    assert report.read_text()==body,name
record('QuantityTypes.txt',raw)
data=dict(status='PASS',toolchain=version,external_commit=pin,external_pin=fingerprint,
          hashes=before,modules=len(mods),kernel=kernels,signatures=len(decls),axioms=union,
          declarations=decls,theorems=list(decls.values()).count('theorem'),
          definitions=list(decls.values()).count('def'),receipt_sha256=sha(here/'QuantityTypes.txt'))
record('QuantityAudit.json',json.dumps(data,indent=2)+'\n')
print('PASS complete quantitative audit',data['theorems'],data['definitions'],round(time.monotonic()-started))
