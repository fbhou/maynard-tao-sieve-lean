"""Exact projection of the angular operator. Values converted to floats
are diagnostics only. All certification tests are rational.
"""
from one import *
from fiber12 import sg,A,z,R
import angular,compress
import factorial as core
from collections import defaultdict
from pathlib import Path
import json,time
n=11
d=n-1
y=times(z,1/R)
c=[F(x,10**12) for x in json.loads((Path(__file__).resolve().parent/'rho.json').read_text())]
W=ex(-sg)
Upper=ex(sg)
Upper[-1]+=F(1,fact(18))
def mass(p):
    a=[F(0)]*(2*max(map(sum,p))+d+3)
    for (j,),w in core.area(p,p).items():a[j+2]=F(2*w,fact(j+2)*core.scale**2)
    return r2t(a)
def reflect(a):
    b,z=uniscale(a)
    r=[0]*len(a)
    for k,w in enumerate(b):
        if not w:continue
        h=1
        for j in range(k+1):
            r[j]+=h*w
            h=-h*(k-j)//(j+1)
    return [F(x,z) for x in r]
def moment(p,L):
    u,z=uniscale(p)
    v=lcm(*range(1,len(p)+L+1))
    w=[0]+[v//k for k in range(1,len(p)+L+1)]
    return [F(sum(x*w[j+i+1] for i,x in enumerate(u)),z*v) for j in range(L+1)]
def hankel(v,r):return [v[j:j+r] for j in range(r)]
def gram0(r,a):return hankel(moment(a,2*r-2),r)
def legrow(i):
    return [(-1)**(i-j)*comb(i,j)*comb(i+j,j) for j in range(i+1)]
def projection(a,L):
    u,z=uniscale(a)
    w=fact(len(u)+L+1)
    return [F(sum(u[k]*(w*fact(k)**2//(fact(k-j)*fact(k+j+1))) for k in range(j,len(u))),z*w) for j in range(L+1)]
def dproj(M,L):
    H,z=compress.ints(M)
    n=len(M)
    V=max(map(len,H))
    b=lcm(*range(1,V+2*L+2))
    q=[0]+[b//i for i in range(1,V+2*L+2)]
    # x^(i+j) times the Duffy Jacobian
    C=[[sum(c*q[k+t+2] for k,c in enumerate(row)) for row in H] for t in range(2*L+1)]
    w=fact(n+2*L+1)
    a=[[sum(c*(w*fact(i+k)*fact(j)//fact(i+k+j+1)) for k,c in enumerate(C[i+j])) for j in range(L+1)] for i in range(L+1)]
    assert a==[list(r) for r in zip(*a)]
    rows=[legrow(i) for i in range(L+1)]
    v=[[sum(c*a[k][j] for k,c in enumerate(row)) for j in range(L+1)] for row in rows]
    u=[[sum(c*v[i][k] for k,c in enumerate(row)) for row in rows] for i in range(L+1)]
    norm=F(sum((2*i+1)*(2*j+1)*x*x for i,vv in enumerate(u) for j,x in enumerate(vv)),(z*w*b)**2)
    return [[F(x,z*w*b) for x in a] for a in u],norm
def mixedcols(lo,r,B0,low):
    t0=time.time()
    # C(s,t) is symmetric in the marked powers.
    P=core.mark(lo)
    A={(i,j,k+2):F(2*w,fact(k+2)*core.scale**2) for (i,j,k),w in core.area(P,P,1,1).items()}
    assert all(A[j,i,k]==v for (i,j,k),v in A.items())
    Q=defaultdict(dict)
    for a,x in P.items():Q[a[0]][a[1:]]=x
    a=[angular.mixed(y,d-1,Q[i]) if i in Q else [0] for i in range(max(Q)+1)]
    # Integrate s^j Z(s) against sum t^i a_i(1-s-t).
    U,Z=compress.ints(a);Y,T=uniscale(y)
    V=max(map(len,U))+len(Y)+r+1
    w=fact(V)
    u=[w//fact(j) for j in range(V+1)]
    H=subtract(B0,mul(c,low))
    K=[];G=[];mass0=gram0(r,low)
    for j in range(r):
        b=[x*fact(j+i) for i,x in enumerate(Y)]
        L=[0]
        for l,row in enumerate(U):
            v=mul([x*fact(k) for k,x in enumerate(row)],b)
            v=[s*u[k+j+1] for k,s in enumerate(v)]
            L=plus(L,[0]*l+ r2t([0]*(j+1)+v))
        B=[F(s,w*T*Z) for s in L]
        dd=defaultdict(F)
        for (i,l,k),x in A.items():
            dd[l,k+i+j+1]+=x*F(fact(k)*fact(i+j),fact(k+i+j+1))
        C=radial(dd)
        G.append([a+(n-1)*b for a,b in zip(mass0[j],moment(C,r-1))])
        K.append(plus([0]*j+H,times(subtract(B,mul(c,C)),n-1)))
        print('column',j,time.time()-t0,flush=True)
    assert G==[list(row) for row in zip(*G)] and compress.lower_det(compress.ints(G)[0])
    return G,K
def invert(G):
    m=len(G)
    A=[row+[F(i==j) for j in range(m)] for i,row in enumerate(G)]
    for i in range(m):
        w=A[i][i];assert w>0
        A[i]=times(A[i],1/w)
        for j in range(m):
            if i!=j:A[j]=subtract(A[j],times(A[i],A[j][i]))
    return [row[m:] for row in A]
def trace(Q,A):return sum(x*y for row,col in zip(Q,A) for x,y in zip(row,col))
def integrateint(a,d):
    z=lcm(*range(1,len(a)+1))
    return F(sum(x*(z//(i+1)) for i,x in enumerate(a)),z*d)
def gramK(K):
    v,d=compress.ints(K)
    h,s=uniscale(W)
    G=[[0]*len(v) for r in v];H=[r.copy() for r in G]
    for i,a in enumerate(v):
        for j in range(i+1):
            t=mul(a,v[j])
            G[i][j]=G[j][i]=integrateint(t,d*d)
            H[i][j]=H[j][i]=integrateint(mul(t,h),s*d*d)
    return G,H
def cap(Q,U):
    # 2 sum over orthogonal degree
    V,s=compress.ints(U)
    B=[[sum((2*j+1)*x*y for j,(x,y) in enumerate(zip(r,v))) for r in V] for v in V]
    return trace(Q,B)/(s*s)
def get(lo,L=44,r=5):
    t0=time.time()
    M,Y,V=angular.angular(y,c,lo,d)
    h,_=angular.norms(M,Y,V,F(0))
    D,hn=dproj(M,L)
    assert h>=hn
    print('tail D',float(h-hn)**.5,'start',time.time()-t0,flush=True)
    low=mass(lo)
    A0=reflect(angular.volume(y,d));B0=reflect(angular.mixed(y,d,lo))
    diag=cm(A0,mul(c,c,low),mul(-2,c,B0))
    G,K=mixedcols(lo,r,B0,low)
    KG,Kw=gramK(K)
    Y=mul(ex(sg),y)
    W0=moment(mul(Y,Y),0)[0]
    KP=[projection(a,L) for a in K];YP=projection(Y,L)
    Q=invert(G);g=trace(Q,KG);gp=cap(Q,KP)
    w=cap([[F(1)]],[YP])
    assert g>=gp and W0>=w
    print('norms',float(g),float(trace(Q,Kw)),float(W0),'tails',float(g-gp)**.5,float(W0-w)**.5,'time',time.time()-t0,flush=True)
    return low,diag,D,h,hn,G,K,KG,Kw,KP,W0,YP

def matrixblock(U,V,C):
    return [r+v for r,v in zip(U,V)]+[list(v)+r for r,v in zip(C,zip(*V))]
def base(D,G,K,Y,B,beta,rr):
    N=len(D)
    A=[[-(n-1)*v for v in row] for row in D]
    R0=K+[Y]
    G0=matrixblock(G,[[0] for row in G],[[1/beta]])
    if rr:
        assert len(B)-1+rr-1<N
        h=[projection(mul(legrow(i),B),N-1) for i in range(rr)]
        G0=matrixblock(G0,[[0]*rr for row in G0],[v[:rr] for v in h])
        R0+=h
    V=matrixblock([times(a,-1) for a in G0],R0,A)
    assert all(row[i]==V[i][j] for j,row in enumerate(V) for i in range(j))
    return V
def check(V,N,eta,l=21):
    d=10**l
    a=[[round(x*d)-len(V)*(i==j) for i,x in enumerate(row)] for j,row in enumerate(V)]
    m=len(V)-N
    for i in range(N):a[i+m][i+m]+=round(eta*F(d,2*i+1))
    prev=1
    for i in range(len(V)):
        p=a[i][i]
        if p*(-1)**min(m,i+1)<=0:return False
        for j in range(i+1,len(V)):
            for k in range(j,len(V)):
                z=p*a[j][k]-a[i][j]*a[i][k]
                assert z%prev==0
                a[k][j]=a[j][k]=z//prev
        prev=p
    return True

def kernelQ(K,Q):
    a,b=uniscale(y);x,z=compress.ints(K)
    q=[integrateint(mul(v,a),b*z) for v in x]
    return sum(t*y0*w for r,t in zip(Q,q) for w,y0 in zip(r,q))
def definite(U,V,scale):
    a=[[x*scale-y for x,y in zip(r,v)] for r,v in zip(U,V)]
    assert compress.lower_det(compress.ints(a)[0])
def compare(P,lo):
    a=P.copy()
    core.add(a,-1,lo)
    high=mass(P);diff=mass(a)
    positive(subtract([F(68,100)**2],mul(W,c,c,high)),'rho')
    positive(subtract([F(6,100000)**2],mul(W,c,c,diff)),'angle substitution')
    positive(subtract([1],mul(c,c,power([1,-1],20))),'rho rest')
    return high,diff
def certificate(data,high,diff):
    low,diag,D,h,hn,G,K,KG,Kw,KP,W0,YP=data
    assert len(G)==5 and len(D)==45
    definite(G,gram0(5,high),2)
    definite(G,gram0(5,diff),F(1,10**7))
    Q=invert(G)
    g=trace(Q,KG);gp=cap(Q,KP)
    w=cap([[F(1)]],[YP])
    assert 0<=h-hn<F(1,10**14)
    assert 0<=g-gp<F(1,10**14) and g<1
    assert 0<=W0-w<F(1,10**14) and W0<2
    vw=trace(Q,Kw)
    qv=kernelQ(K,Q)
    print('weighted cost',float(vw),'projection',float(qv),flush=True)
    assert vw<F(238,1000) and qv>F(204,1000)
    # Polynomial allowance in the diagonal bound.
    # The numerical polynomial comes from rounded Legendre coefficients.
    f=[F(0)]
    for i,x in enumerate(projection(diag,24)):
        v=F(round(x*(2*i+1)*10**13),10**13)
        f=plus(f,times(legrow(i),v))
    error=F(5,10**6)
    positive(plus([error],subtract(f,diag)),'diag')
    theta=F(45,1000)
    beta=F(1,5)
    eta=F(12,10000)
    B=cm(times(ex(sg),theta),times(f,-1),[-error-eta-F(4,100000)])
    positive(B,'extra diagonal allowance')
    V=base(D,G,KP,YP,B,beta,20)
    assert len(V)==71
    assert check(V,len(D),eta-F(1,10**5))
    print('PASS: angular operator, squared bound 0.045',flush=True)
def go(P,lo):
    high,diff=compare(P,lo)
    certificate(get(lo),high,diff)

