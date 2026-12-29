"""Generate or verify a contiguous sequence of Lean files.

The input has one Lucas witness (index, exponent, prime, base) per row.
No primality test here is used as a premise in Lean.
"""
from pathlib import Path
from functools import lru_cache
from math import isqrt, prod
import argparse, sys

here=Path(__file__).resolve().parent
digits=3011
start=224*10**1998
finish=3*10**digits
step=16
def endpoints():
    t=[start]
    while t[-1]<finish:t.append(268*t[-1]//100)
    return t
cuts=endpoints()
n=len(cuts)-1

@lru_cache(None)
def primes_below():
    cap=1<<20
    a=bytearray(b'\1')*cap
    for i in range(2,isqrt(cap)+1):
        if a[i]:a[i*i::i]=bytes((cap-1-i*i)//i+1)
    return [i for i in range(2,cap) if a[i]]

@lru_cache(None)
def node(q):
    assert 2<q<2**40
    fs=[];r=q-1
    for p in primes_below():
        if p*p>r: break
        while not r%p:
            fs.append(p)
            r//=p
    if r>1:fs.append(r)
    assert prod(fs)==q-1
    a=next(t for t in range(2,4096)
           if pow(t,q-1,q)==1 and all(pow(t,(q-1)//p,q)!=1 for p in set(fs)))
    return a,fs

def tree(q):
    seen={2}
    out=[]
    def visit(r):
        if r in seen:return
        a,fs=node(r)
        for t in fs:visit(t)
        seen.add(r)
        out.append(f"({r},{a},[{','.join(map(str,fs))}])")
    visit(q)
    return '['+','.join(out)+']'

def read(path):
    rows={}
    for line in path.read_text().splitlines():
        i,s,q,a=map(int,line.split())
        assert 0<=i<n and i not in rows
        assert 0<s and 2436559<q<2**40 and 1<a<512
        z=6*q**s
        assert z<=cuts[i]<cuts[i+1]<=271*z//100
        rows[i]=s,q,a
    return rows

def entry(row):
    s,q,a=row
    return f"(⟨{q},{s},{tree(q)}⟩,{a})"

def module(i):return f"B{i:04d}"
def bound(rows,i):
    if i==0:return "(224 * 10^1998)"
    if i==n:return "(4 * 10^3011)"
    s,q,_=rows[i-1]
    return f"(271*(6*{q}^{s})/100)"

def block(rows,i,j):
    name=module(i)
    entries=',\n'.join('  '+entry(rows[t]) for t in range(i,j))
    return f"""import verification.ladder.LongTest

namespace Erdos287.LongPower
set_option maxRecDepth 60000

def rows{name} : List Entry := [
{entries}]

theorem test{name} : test {bound(rows,i)} {bound(rows,j)} rows{name} = true := by
  decide +kernel

end Erdos287.LongPower
"""

def parts():
    return [(i,min(i+step,n)) for i in range(0,n,step)]

def assemble():
    imports="import verification.ladder.LongSound\n"
    imports+=''.join("import verification.ladder."+module(i)+"\n" for i,j in parts())
    def join(batch):
        if len(batch)==1:return "(test_sound test"+module(batch[0][0])+")"
        k=len(batch)//2
        return "(Erdos287.Power.bridge "+join(batch[:k])+"\n  "+join(batch[k:])+")"
    return imports+"""
namespace Erdos287.LongPower

theorem chain : Erdos287.Power.Span (224 * 10^1998) (4 * 10^3011) :=
  """+join(parts())+"""

end Erdos287.LongPower
"""

def generated(rows,partial=False):
    for i,j in parts():
        if partial and not all(k in rows for k in range(max(0,i-1),j)):continue
        yield module(i)+'.lean',block(rows,i,j)
    if len(rows)==n:yield 'LongChain.lean',assemble()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--data',type=Path,default=here/'witnesses.tsv')
    ap.add_argument('--emit',action='store_true')
    ap.add_argument('--partial',action='store_true')
    args=ap.parse_args()
    rows=read(args.data)
    if not args.partial:
        assert sorted(rows)==list(range(n))
        assert args.data.read_text()==''.join('\t'.join(map(str,(i,*rows[i])))+'\n' for i in range(n))
    count=0
    for name,content in generated(rows,args.partial):
        p=here/name
        if p.exists():assert p.read_text()==content,name
        elif args.emit:p.write_text(content)
        else:raise FileNotFoundError(p)
        count+=1
    if not args.partial:
        assert {x.name for x in here.glob('B*.lean')}=={module(i)+'.lean' for i,j in parts()}
    print('PASS generation',len(rows),n,count)
if __name__=='__main__':
    assert __debug__
    main()
