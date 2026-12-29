"""Produce the small Lucas base for each candidate. Pure preparation.
Uses gmpy2, matching search.py. The verifier does not assume primality.
"""
import sys, os, argparse, multiprocessing
from pathlib import Path
import gmpy2 as g

def find(row):
    i,s,q=row
    assert 2436559<q<2**40 and s>0
    h=g.mpz(q)**(s-1)
    p=6*q*h+1
    for a in range(2,512):
        w=g.powmod(a,h,p)
        v=g.powmod(w,q,p)
        if v**6%p==1 and v**2%p!=1 and v**3%p!=1 and w**6%p!=1:
            return (i,s,q,a)
    raise RuntimeError("Lucas witness not found",i)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("progress",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--jobs",type=int,default=3)
    ap.add_argument("--limit",type=int)
    opts=ap.parse_args()
    assert opts.progress.resolve()!=opts.output.resolve()
    rows=[tuple(map(int,line.split()[:3])) for line in opts.progress.read_text().splitlines()]
    done={}
    if opts.output.is_file():
        for line in opts.output.read_text().splitlines():
            i,s,q,a=map(int,line.split())
            assert i not in done
            done[i]=(s,q)
    assert len(rows)==len({i for i,_,_ in rows})
    assert all((i,s,q) in rows for i,(s,q) in done.items())
    rows=[r for r in rows if r[0] not in done]
    if opts.limit:rows=rows[:opts.limit]
    with multiprocessing.Pool(opts.jobs) as pool, opts.output.open("a",buffering=1) as f:
        for row in pool.imap(find,rows):
            print(*row,sep="\t",file=f)
    print('PASS Lucas preparation',len(done),len(rows))
if __name__=="__main__":
    assert __debug__
    main()
