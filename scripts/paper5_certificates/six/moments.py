"""Exact polynomial integrals for the six-dimensional comparison.
The k=l=2 contraction joins the two exterior coordinates in reverse order.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'five'))
from profiles import *
from math import prod
import subprocess, os, time
def tv(P,k=1):
    # multiply by (1-t)^k where t first
    out=defaultdict(int)
    for a,c in P.items():
        for j in range(k+1):
            out[(a[0]+j,)+a[1:]]+=(-1)**j*comb(k,j)*c
    return simple(out)
def symmetric_reps(P,k=0):
    # compress each group in P (symmetric among a[k:]) since Q is symmetric
    g=defaultdict(int)
    for a,c in P.items():g[a[:k]+tuple(sorted(a[k:]))]+=c
    return simple(g)

def area(P,Qp,ik=0,jk=0):
    d=len(next(iter(P)))-ik
    assert len(next(iter(Qp)))-jk==d
    t0=time.time()
    def contents(A):
        return str(len(A))+'\n'+''.join(' '.join(map(str,a))+' '+str(c)+'\n' for a,c in A.items())
    # Before using permutation compression check full symmetry of Qp in
    # the integrated axes. Adjacent transpositions generate permutations.
    for a,c in Qp.items():
        for j in range(jk,len(a)-1):
            assert Qp.get(a[:j]+(a[j+1],a[j])+a[j+2:],0)==c
    P=symmetric_reps(P,ik)
    data=f'{d} {ik} {jk}\n'+contents(P)+contents(Qp)
    exe=Path(os.environ['PAIR_EXE']).resolve()
    out=subprocess.check_output([str(exe)],input=data.encode()).decode()
    g={}
    for line in out.splitlines():
        a,b,c=map(int,line.split())
        z=(b,)
        for i in range(2 if ik+jk==4 else ik+jk):
            a,k=divmod(a,80)
            z=(k,)+z
        assert a==0 and z not in g
        g[z]=c
    print('factorials',d,ik,jk,len(P),len(Qp),len(g),round(time.time()-t0,2),flush=True)
    return g
def symprodA(p):
    # ∫_{|Y|≤R} (R+t-|Y|)(R+s-|Y|) p²
    t=defaultdict(Q)
    for (d,),w in area(p,p).items():
        t[0,0,d+2]+=Q(2*w,F(d+2))
        t[1,0,d+1]+=Q(w,F(d+1));t[0,1,d+1]+=Q(w,F(d+1))
        t[1,1,d]+=Q(w,F(d))
    return t
def kernel(p,n,B,z):
    a=symprodA(p)
    # C ∫(R+t-|Y|)p(Y)(R-|Z|)p(s,Z)
    for (i,j,d),w in area(p,p,1,1).items():
        w*=n-1
        # R-|Z|=(R-|Y|)+u
        a[j,0,d+i+3]+=Q(w*F(i)*(i+3),F(d+i+3))
        a[j,1,d+i+2]+=Q(w*F(i)*(i+2),F(d+i+2))
    for (i,u,j,d),w in area(p,B,1,2).items():
        # U_s(t,Z)B_t(s,Z)
        a[j,i+u,d+1]-=Q((n-1)*w,z*F(d+1))
    return simple(a)
def diag(p,n,M):
    # B=(m-L)U−ΣK_i U
    P=extend(p);U=shiftL(P)
    p2,d=step(P,n-1,False,True)
    z=d*M.denominator
    B={}
    add(B,M.numerator*d, U)
    add(B,-z,shiftL(U));add(B,-M.denominator,p2)
    B=simple(B)
    Z=B.copy(); add(Z,-M.numerator*d,U); add(Z,M.numerator*d,tv(U))
    Z=simple(Z)
    iz0={(0,)+a[1:]:c for a,c in Z.items() if a[0]==0}
    add(Z,-1,tv(iz0,4))
    Z=simple(Z)
    Z={(a[0]-1,)+a[1:]:c for a,c in Z.items()}
    assert min(a[0] for a in Z)>=0
    g=[defaultdict(Q) for i in range(3)]
    for (k,),w in area(p,p).items():
        g[0][0,k+2]+=Q(2*w,F(k+2))
    # ∫Z(t)^2 * t² and ∫U(t) Z(t) t
    for (i,j,k),w in area(Z,Z,1,1).items():
        g[1][i+j,k]+=Q(w,z*z*F(k))
    for (i,k),w in area(Z,p,1,0).items():
        g[2][i,k+1]+=Q(w,z*F(k+1))
    return g,B,z,{(a[0]+1,)+a[1:]:c for a,c in Z.items()},iz0

def gramall(p,n,l):
    out={}
    same=area(p,p);other=area(p,p,1,1)
    for i in range(l+1):
        for j in range(i+1):
            f=defaultdict(int)
            for (d,),c in same.items():f[d+1+i+j]+=n*c*F(i+j)
            for (u,v,d),c in other.items():
                f[d+2+i+j+u+v]+=n*(n-1)*c*F(i+v)*F(j+u)
            out[i,j]=[{k+b:Q(w*prod(range(k,k+b)),F(k+b)) for k,w in f.items()} for b in range(3)]
    return out


scale=10**16
M=Q(2007145144351684,10**15)
def trial():
    V=[int(x) for x in (here/'coeff_4_26.txt').read_text().split()]
    assert len(V)==len(tab(26,4))
    return ordpoly(V,26,4)

def cross(p,n,l,Z,z):
    ZZ={(a,b,k): Q(w*(n-1),z*z*F(k)) for (a,b,k),w in area(Z,Z,2,2).items()}
    ZV=defaultdict(Q); ZH=[defaultdict(Q) for _ in range(l+1)]
    for (i,d),w in area(Z,p,1,0).items():
        ZV[i,0,d+1]+=Q(w,z*F(d+1))
        ZV[i+1,0,d]+=Q(w,z*F(d))
        for j in range(l+1):ZH[j][i+j,d+1]+=Q(w,z*F(d+1))
    for (i,a,j,d),w in area(Z,p,2,1).items():
        w*=n-1
        ZV[i+j,0,d+a+2]+=Q(w*F(a)*(a+2),z*F(d+a+2))
        for u in range(l+1):ZH[u][i+j,d+a+u+2]+=Q(w*F(a+u),z*F(d+a+u+2))
    return ZZ,ZV,ZH

def all_tables(progress=lambda name,x:None):
    p=trial();n=5;l=4
    t=time.time()
    g,B,z,Z,b0=diag(p,n,M)
    print('sections',time.time()-t,flush=True)
    progress('sections',(g,B,z,Z,b0))
    K=kernel(p,n,B,z)
    print('kernel',time.time()-t,flush=True)
    progress('kernel',K)
    G=gramall(p,n,l)
    print('gram',time.time()-t,flush=True)
    progress('gram',G)
    A=cross(p,n,l,Z,z)
    print('cross',time.time()-t,flush=True)
    progress('cross',A)
    Z0={a[1:]:c for a,c in b0.items()}
    R=defaultdict(Q)
    for (i,j,k),w in area(Z0,Z0,1,1).items():
        R[i+j,k]+=Q(w,z*z*F(k))
    y=defaultdict(Q)
    for (i,j,k),w in area(p,p,1,1).items():y[i+j,k+2]+=Q(2*w,F(k+2))
    d1={tuple([a[0]-1]+list(a[1:])):a[0]*c for a,c in shiftL(p).items() if a[0]}
    deriv=defaultdict(Q)
    for (i,j,k),w in area(d1,d1,1,1).items():deriv[i+j,k]+=Q(w,F(k))
    out=dict(D=g,K=K,G=G,M=M,n=n,l=l,A=A,R=R,Y=y,deriv=deriv)
    print('axes',time.time()-t,flush=True)
    progress('all',out)
    return out
def normalize(s):
    ZZ,ZV,ZH=s['A']
    for x in s['D']+[s['K'],s['R'],s['Y'],s['deriv'],ZZ,ZV]+ZH+[b for v in s['G'].values() for b in v]:
        for i in x:x[i]/=scale**2
    return s

