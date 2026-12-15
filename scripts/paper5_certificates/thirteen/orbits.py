"""Additional integral routines for the reduced kernel certificate."""
import factorial as m
from fractions import Fraction as Q
from collections import defaultdict
from pathlib import Path
from math import factorial as F, prod
import subprocess,os,time,tempfile

import fast13
def tag(p,k=0):
    return fast13.mark(p,k)

paired=fast13.collect
def raw(p,M):
    P=m.extend(p)
    U=m.mult_l(P)
    p2,d=m.integral_step(p)
    z=d*M.denominator
    Z={}
    m.add(Z,M.numerator*d,m.tv(U))
    m.add(Z,-z,m.mult_l(U))
    m.add(Z,-M.denominator,p2)
    return z,m.simple(Z)
def trace0(Z):
    return {a[1:]:v for a,v in Z.items() if a[0]==0}
def choose(n):
    return [(-1)**i*m.comb(n,i) for i in range(n+1)]
def normres(Z,n):
    # Squared norm on (1-t) Delta of
    # (Z(t,Y)-(1-t)^(n-1) Z(0,Y))/t before its constant denominator.
    G=defaultdict(int)
    B=trace0(Z)
    for (i,j,k),v in paired(Z,Z,1,1):
        G[i+j,k]+=v
    for (i,k),v in paired(Z,B,1,0):
        for j,c in enumerate(choose(n-1)):G[i+j,k]-=2*c*v
    for (k,),v in paired(B,B,0,0):
        for j,c in enumerate(choose(2*n-2)):G[j,k]+=c*v
    assert all(i>=2 or v==0 for (i,k),v in G.items())
    return {(i-2,k):Q(v,F(k)) for (i,k),v in G.items() if v}
def section(p,n,M):
    z,Z=raw(p,M)
    U={(0,k+2):Q(2*w,F(k+2)) for (k,),w in paired(p,p,0,0)}
    H={a:v/(z*z) for a,v in normres(Z,n).items()}
    X=defaultdict(int)
    for a,w in paired(Z,p,1,0):X[a]+=w
    for (k,),w in paired(trace0(Z),p,0,0):
        for j,c in enumerate(choose(n-1)):X[j,k]-=c*w
    assert all(i>=1 or v==0 for (i,k),v in X.items())
    Y={(i-1,k+1):Q(v,z*F(k+1)) for (i,k),v in X.items() if v}
    return [U,H,Y],z,Z,{(i,k):w for (i,k),w in X.items() if w}
def kernel_cross(p,n,M,l,Z,z,X,lowZ,lowz):
    # Use B_t=Ztilde_t+m t Uhat_t+(1-t)^(n-1) B_*.
    # The three-exterior-power contraction is shared by K, ZV and ZH.
    K=m.symprodA(p)
    for (i,j,d),w in paired(tag(p),tag(p),1,1):
        w*=n-1
        K[j,0,d+i+3]+=Q(w*F(i)*(i+3),F(d+i+3))
        K[j,1,d+i+2]+=Q(w*F(i)*(i+2),F(d+i+2))
        K[j,i+1,d+2]-=Q(2*w,F(d+2))*M
    R=trace0(Z)
    ZZ={(a,b,k):Q(w*(n-1),lowz*lowz*F(k)) for (a,b,k),w in paired(tag(lowZ,1),tag(lowZ,1),2,2)}
    ZV=defaultdict(Q); ZH=[defaultdict(Q) for _ in range(l+1)]
    for (i,d),w in X.items():
        ZV[i,0,d+1]+=Q(w,z*F(d+1))
        ZV[i+1,0,d]+=Q(w,z*F(d))
        for j in range(l+1):ZH[j][i+j,d+1]+=Q(w,z*F(d+1))
    for (a,j,d),w in paired(tag(Z,1),tag(p),2,1,joined=True):
        i=0
        w*=n-1
        K[a,i+j,d+1]-=Q(w,z*F(d+1))
        ZV[i+j,0,d+a+2]+=Q(w*F(a)*(a+2),z*F(d+a+2))
        for u in range(l+1):ZH[u][i+j,d+a+u+2]+=Q(w*F(a+u),z*F(d+a+u+2))
    # The raw term in K already includes (1-t)^(n-1) B_*.
    # Remove it from ZV and ZH.
    for (a,j,d),w in paired(tag(R),tag(p),1,1):
        w*=n-1
        for i,c in enumerate(choose(n-1)):
            ZV[i+j,0,d+a+2]-=Q(c*w*F(a)*(a+2),z*F(d+a+2))
            for u in range(l+1):ZH[u][i+j,d+a+u+2]-=Q(c*w*F(a+u),z*F(d+a+u+2))
    return m.simple(K),(ZZ,m.simple(ZV),[m.simple(a) for a in ZH])

def checked_tables(p,n,M,lowp,lowM,eta,l=4,track=lambda name,value:None):
    # Keep the high profile for the diagonal, the interaction and both
    # residual/Gram cross terms. Only the off-diagonal residual pair uses lowp.
    from one import radial,r2t,positive,subtract,times
    from math import factorial as fac
    g,z,Z,X=section(p,n,M)
    track("sections",(g,None,z,None,{(0,)+a:v for a,v in trace0(Z).items()}))
    lowz,small=raw(lowp,lowM)
    A={a:v*lowz for a,v in Z.items()}
    for a,v in small.items():
        b=a
        A[b]=A.get(b,0)-v*z
    denom=z*lowz
    gap={a:v/(denom*denom) for a,v in normres(A,n).items()}
    del A
    m.add(small,-1,m.tv({(0,)+a:v for a,v in trace0(small).items()},n-1))
    lowZ=m.simple(small)
    del small
    track("gap",gap)
    a=r2t(radial(gap))
    assert not any(a[:n+1])
    positive(subtract(times(radial(g[0],n+1),eta**2),[0]+r2t(a[n+1:])),'profile substitution')
    print('PASS: replacement with residual factor',float(eta),flush=True)
    K,terms=kernel_cross(p,n,M,l,Z,z,X,lowZ,lowz)
    Z0=trace0(Z)
    del Z,lowZ
    track("kernel",(K,terms))
    G=m.gramall(p,n,l)
    mark,area,mult_l=tag,m.area,m.mult_l
    R=defaultdict(Q)
    for (i,j,k),w in area(mark(Z0),mark(Z0),1,1).items():
        R[i+j,k]+=Q(w,z*z*F(k))
    y=defaultdict(Q)
    for (i,j,k),w in area(mark(p),mark(p),1,1).items():y[i+j,k+2]+=Q(2*w,F(k+2))
    d1={(a[0]-1,)+a[1:]:a[0]*c for a,c in tag(mult_l(p,0)).items() if a[0]}
    deriv=defaultdict(Q)
    for (i,j,k),w in area(d1,d1,1,1).items():deriv[i+j,k]+=Q(w,F(k))

    out=dict(D=g,K=K,G=G,M=M,n=n,l=l,A=terms,R=R,Y=y,deriv=deriv)
    return m.normalize(out)
