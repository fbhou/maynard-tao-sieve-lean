from functools import lru_cache
from collections import defaultdict
from math import factorial as F, comb, lcm
from fractions import Fraction as Q
from pathlib import Path
root=Path(__file__).resolve().parent
cache=lru_cache(maxsize=None)
@cache
def ix(d,n):
    if n==0:return [()]
    return [(x,)+l for x in range(d+1) for l in ix(d-x,n-1)]
@cache
def den(a):
    w=1
    for x in a:w*=F(x)
    return w
@cache
def lp(d,n):
    # (1-X)^d
    return [(a,(-1)**sum(a)*F(d)//(F(d-sum(a))*den(a))) for a in ix(d,n)]
def shiftL(P,r=1):
    R=defaultdict(int)
    for a,c in P.items():
        if c:
            for b,m in lp(r,len(a)):R[tuple(x+y for x,y in zip(a,b))]+=c*m
    return {a:c for a,c in R.items() if c}
def add(A,c,P):
    for i,p in P.items():A[i]=A.get(i,0)+c*p
def simple(P):
    return {a:c for a,c in P.items() if c}
def extend(P):
    return {(0,)+a:c for a,c in P.items()}
def step(P,dim,divide=True,extra=False):
    L=max(map(max,P))
    Z=lcm(*range(1,L+3))
    j=int(extra)
    blocks=[defaultdict(int) for _ in range(L+3)]
    for a,p in P.items():
        k=a[j]
        u=list(a);u[j]=0
        blocks[k+2-int(divide)][tuple(u)]+=p*(Z//((k+1)*(k+2)))
        u[j]=1
        blocks[k+1-int(divide)][tuple(u)]+=p*(Z//(k+1))
    w={}
    for b in reversed(blocks):
        w=shiftL(w);add(w,1,b)
    m=defaultdict(int)
    for a,p in w.items():
        if not p:continue
        for k in range(j,j+dim):
            b=list(a);b[k],b[j]=b[j],b[k];m[tuple(b)]+=p
    return simple(m),Z
def datafile(d,n=3):
    return root/('coeff_%d_%d.txt'%(n,d))

def load_basis(d,n=3):
    return list(map(int,datafile(d,n).read_text().split()))
def tab(d,n=3):return [a for a in ix(d,n) if all(a[i]>=a[i+1] for i in range(n-1))]
def ord0(a):return tuple(sorted(a,reverse=True))
def bernexact(W,d,n,r):
    v=tab(d,n)
    h=tab(d+1,n)
    z=lcm(*range(1,d+3))
    # W dict symmetric coefficients with extension off simplex at degree d+1
    U={a:w for a,w in zip(v,W)};Z={}
    for a in h:
        s=d+1-sum(a)
        t=s*U.get(a,0)
        L=t*z;Y=t
        for i,x in enumerate(a):
            if x>0:Y+=x*U[ord0(a[:i]+(x-1,)+a[i+1:])]
            for k in range(min(s,s+x-1)+1):
                L+=(s+x-k)*U[ord0(a[:i]+(k,)+a[i+1:])]*(z//(s+1))
        Z[a]=r.denominator*L-r.numerator*z*Y
    return Z,r.denominator*z*(d+1)
@cache
def transform(n):
   # coefficients T_j(2x-1) of B^n_k times 4^n
   return [[comb(n,k)*(2 if j>0 else 1)*sum(comb(2*k,i)*comb(2*n-2*k,n+j-i)*((-1)**(n+j-i+n-k)) for i in range(max(0,n+j-2*n+2*k),min(2*k,n+j)+1)) for k in range(n+1)] for j in range(n+1)]
def sup(Z,d,n,Qd):
    def rec(h,k):
        m=d-sum(h)
        if k==0:return [Z[ord0(h)]]
        T=transform(m)
        B=[rec(h+(j,),k-1) for j in range(m+1)]
        o=[]
        for i in range(d+1):
            if i>m:
                o.extend([0]*len(B[0]));continue
            w=T[i]
            for b in zip(*B):
                o.append(sum(z*v for v,z in zip(b,w))*4**(d-m))
        return o
    c=rec((),n)
    return Q(sum(map(abs,c)),Qd*4**(n*d))
def ordpoly(W,d,n): 
    h={a:w for a,w in zip(tab(d,n),W)}
    # z^a coefficient equals binomial(d,a) * multivariate forward difference
    # z3 with forward differences direction-by-direction
    dct={a:h[ord0(a)] for a in ix(d,n)}
    for j in range(n):
        dct={a:sum((-1)**(a[j]-i)*comb(a[j],i)*dct[a[:j]+(i,)+a[j+1:]] for i in range(a[j]+1)) for a in ix(d,n)}
    return {a:z*(F(d)//den(a+(d-sum(a),))) for a,z in dct.items()}
def elevate(z,d,e,n):
    v={a:w for a,w in zip(tab(d,n),z)}
    for i in range(d+1,e+1):
        u={}
        for a in tab(i,n):
            r=(i-sum(a))*v.get(a,0)
            for j,x in enumerate(a):
                if x>0:r+=x*v[ord0(a[:j]+(x-1,)+a[j+1:])]
            u[a]=r
        v=u
    return v
