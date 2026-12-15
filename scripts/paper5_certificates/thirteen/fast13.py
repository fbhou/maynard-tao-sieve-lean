"""Orbit contractions with compressed output for the three marked positions."""
import subprocess,time,os,tempfile
from pathlib import Path
import factorial as tables
import reduced
from collections import defaultdict
njobs=3

def mark(P,k=0):
    return reduced.Stream(P,k)
def collect(P,Q,ik,jk,joined=False):
    """For joined=True return (a,i+j,d) for exterior powers (i,a) and (j)."""
    t0=time.time()
    exe=Path(os.environ['PAIR_EXE']).resolve()
    def source(U,s):
        if isinstance(U,reduced.Stream):
            assert s==U.k+1
            return U.p,1
        return U,0
    p,m=source(P,ik);q,l=source(Q,jk)
    d=len(next(iter(p)))-ik
    assert d==len(next(iter(q)))-jk
    same=(p is q and ik==jk and m==l)
    assert joined==(ik+jk==3)
    with tempfile.TemporaryFile(dir=exe.parent) as src,tempfile.TemporaryFile(dir=exe.parent) as raw:
        src.write(f'{d} {ik} {jk} {m} {l} {int(same)} {int(joined)} {njobs}\n'.encode())
        for A in ((p,) if same else (p,q)):
            src.write(f'{len(A)}\n'.encode())
            for a,c in A.items():
                src.write((' '.join(map(str,a))+' '+str(c)+'\n').encode())
        src.seek(0)
        subprocess.run([str(exe)],stdin=src,stdout=raw,check=True)
        raw.seek(0)
        count=0
        for line in raw:
            a,b,c=map(int,line.split())
            z=(b,)
            for j in range(min(ik+jk,2)):
                a,k=divmod(a,128)
                z=(k,)+z
            assert a==0
            count+=1
            yield z,c
        print('factorials',d,ik,jk,len(p),len(q),m,l,count,round(time.time()-t0,2),flush=True)
def area(P,Q,ik=0,jk=0):
    return dict(collect(P,Q,ik,jk))
def install(threads=3):
    global njobs
    assert 1<=threads<=8
    njobs=threads
    tables.area=area
    import dual
    dual.gram=gram
    tables.mark=mark
    tables.orderpoly_fast=orderpoly_fast

# The backward recurrence only needs the preceding total degree.
from factorial import indices,ord0,F,simple
from math import comb,prod
def orderpoly_fast(V,d,n):
    A=sorted((a[::-1] for a in indices(n,d)))
    assert len(V)==len(A)
    table=dict(zip(A,V))
    W={}
    G={};level={};j0=-1
    for a in sorted(A,key=sum):
        s=sum(a);t=[0]*s
        if s!=j0:G,level,j0=level,{},s
        for j,y in enumerate(a):
            if y:
                b=ord0(a[:j]+(y-1,)+a[j+1:])
                for i,z in enumerate(G[b]):t[i]+=y*z
        assert all(z%(s-i)==0 for i,z in enumerate(t))
        t=[z//(s-i) for i,z in enumerate(t)]+[table[a]]
        c=sum((-1)**(s-i)*z for i,z in enumerate(t))
        level[a]=t
        W[a[::-1]]=c*(F(d)//prod(F(i) for i in a+(d-s,)))
    return simple(W)

from functools import lru_cache
@lru_cache(maxsize=None)
def gram(n,d):
    import dual
    I=dual.basis(n,d)
    rows={}
    degrees=[sum(a) for a in I]
    counts=[dual.mult(a) for a in I]
    # W(a,h) is the sum of binom(a,h') over the distinct permutations h' of h.
    for i,a in enumerate(I):
        w=defaultdict(int)
        for k,x in enumerate(a):
            if x:
                b=tuple(sorted(a[:k]+(x-1,)+a[k+1:]))
                for j,v in rows[b].items():w[j]+=x*v
        for j,v in w.items():
            r=degrees[i]-degrees[j]
            assert r>0 and v%r==0
            w[j]=v//r
        w[i]=1
        rows[a]=dict(w)
    B=[{} for a in I]
    for i,a in enumerate(I):
        for j,v in rows[a].items():
            u=counts[i]*v
            assert u%counts[j]==0
            B[i][j]=u//counts[j]
    G=[[0]*len(I) for a in I]
    for i,b in enumerate(B):
        h=tuple(b.items())
        for j in range(i+1):
            a=rows[I[j]]
            v=counts[j]*sum(c*a.get(k,0) for k,c in h)
            G[i][j]=G[j][i]=comb(2*d-degrees[i]-degrees[j],d-degrees[i])*v
    return G

