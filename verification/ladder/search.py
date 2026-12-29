"""Find prime-power interval witnesses. Requires gmpy2. This is optional.
Only the data produced by this search enter the Lean proofs.
A modular check here is a filter. No probabilistic conclusion is used.
"""
import argparse, os, sys, time
from pathlib import Path
import multiprocessing as mp
import gmpy2 as g
from gmpy2 import mpz

assert __debug__
first=224*mpz(10)**1998
def chain(digits):
    t=first
    out=[]
    while t<3*mpz(10)**digits:
        u=268*t//100
        out.append((len(out),t,u))
        t=u
    return out

small=g.primorial(200000)
def search(params):
    idx,t,u=params
    start=time.process_time()
    trial=passed=0
    bits=t.bit_length()
    for s in range((bits+38)//39,(bits+34)//35+1):
        # Fermat gives 7 | 6 q^s + 1 whenever 6 | s and q > 7 is prime.
        if s%6==0:
            continue
        cap=g.iroot(t//6,s)[0]
        lower=g.iroot((100*u-1)//(271*6),s)[0]+1
        assert lower>2436559 and cap<2**40
        q=cap-g.f_mod(cap+1,2)
        while q>=lower:
            if pow(int(q)%7,s,7)!=1 and g.is_prime(q,1):
                trial+=1
                z=6*q**s
                assert z<=t and u<=271*z//100
                p=z+1
                if g.gcd(p,small)==1:
                    passed+=1
                    w=g.powmod(2,z//q,p)
                    if g.powmod(w,q,p)==1 and g.gcd(w-1,p)==1:
                        return idx,s,int(q),trial,passed,round(time.process_time()-start,3),bits
            q-=2
    raise RuntimeError("no witness in this strip",idx)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--digits",type=int,default=3000)
    ap.add_argument("--jobs",type=int,default=8)
    ap.add_argument("--output",type=Path,required=True)
    ap.add_argument("--limit",type=int)
    ap.add_argument("--sample",type=int)
    ap.add_argument("--after",type=int,default=0)
    opt=ap.parse_args()
    assert 2001<=opt.digits<=10000 and 1<=opt.jobs<=32
    allrows=chain(opt.digits)
    done=set()
    if opt.output.exists():
        for r in opt.output.read_text().splitlines():
            i,s,q=map(int,r.split()[:3])
            assert i not in done
            done.add(i)
            if i>=len(allrows):continue
            _,t,u=allrows[i]
            z=6*mpz(q)**s
            assert z<=t and u<=271*z//100
    items=allrows
    if opt.sample:
        assert opt.sample>1
        items=[allrows[t*(len(allrows)-1)//(opt.sample-1)] for t in range(opt.sample)]
    items=[r for r in items if r[0] not in done and r[0]>=opt.after]
    if opt.limit:items=items[:opt.limit]
    print('dimensions',len(allrows),len(done),len(items),'bits',first.bit_length(),allrows[-1][2].bit_length(),flush=True)
    t0=time.monotonic()
    with mp.get_context("fork").Pool(opt.jobs) as pool, opt.output.open("a",buffering=1) as f:
        for j,row in enumerate(pool.imap_unordered(search,items,chunksize=1),start=1):
            print(*row,sep="\t",file=f)
            print(j,len(items),int(time.monotonic()-t0),*row,flush=True)
if __name__=="__main__":
    main()
