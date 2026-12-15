import json
from one import *
from pathlib import Path
from math import factorial,prod
import angular,os,pickle
here=Path(__file__).resolve().parent
D=json.loads((here/'normal.json').read_text())
sg=F(D['sg'],10**9);A=F(D['A'],10**9);q=[F(x,10**12) for x in D['q']];w=[F(x,10**12) for x in D['w']]
n=10
v=[A]+times(w,n-2)
psi=[F(x,10**12) for x in D['psi']]
m=F(999775,1000000)
z=[F(x,10**20) for x in D['z']]
R=F(D['S'],10**10)
def fibers():
    positive(w,'w');positive(q,'q')
    assert psi[0]==1 and A>0 and 0<sg<F(132,100)
    def dot(x,y):
        return sum(F(c,i+2) for i,c in enumerate(mul(x,y)))
    d=plus([1],r2t(q))
    H=[]
    den=[1];num=[0]
    for j in range(len(psi)-1):
        a=[0]*j+[1]
        for h in H:a=subtract(a,times(h,dot(a,h)/dot(h,h)))
        H.append(a)
        y=[0]+[-psi[k]*dot([0]*(k-1)+[1],a) for k in range(1,len(psi))]
        e=mul(dot(a,a),plus(d,[F((-1)**j,j+1)]))
        num=plus(mul(num,e),mul(y,y,den))
        den=mul(den,e)
    positive(subtract(mul(den,subtract([1],mul(m,ex(-sg)))),num),'fiber')
    for sign in (-1,1):
        positive(plus(mul(v,F(1,10**8)),times(subtract(mul(v,z),psi),sign)),'reciprocal')
    W=ex(sg); H=mul(W,z,z)
    nn=sum(x/(i+1) for i,x in enumerate(H))
    W[-1]+=F(1,fact(18))
    Q=mul(W,z,z)
    nn2=sum(x/(i+1) for i,x in enumerate(Q))
    print('angular normalization',float(R),float(nn),float(nn2),flush=True)
    assert F(131,1000)<R<F(132,1000)
    assert (R-F(5,10**7))**2<nn<=nn2<(R+F(5,10**7))**2
    Z=mul(W,v,z,z)
    a=sum(x/(i+1) for i,x in enumerate(Z))
    print('fiber bound',float((n-2)*sum(W)*(a+F(2,10**6))/m),flush=True)
    assert (n-2)*sum(W)*(a+F(2,10**6))<=m
def fall(v,k):return prod(v-j for j in range(k))
def scalar(n=10,degree=14,top=F(151095,100000)):
    u=F(1,n)
    assert len(q)==len(w) and degree>=len(q)-2
    L=len(q)
    def check(h):
        b=[A]+[x*k for x,k in zip(w,h)]
        a=[top]+[-x*sum(h[j]*comb(i,j)*(-1)**j for j in range(i+1)) for i,x in enumerate(q)]
        positive(a,'gap')
        positive(subtract(mul(a,ex(sg)),b),'coercive')
    check([u**k for k in range(L)])
    for i in range(degree+1):
        for j in range(i,degree-i+1):
            h=[F(1)]
            for k in range(1,L):
                v=sum(F(fall(i,p)*fall(j,a),fall(degree,p+a))*u**(k-1-p-a)
                      for p in range(k) for a in range(k-p))
                h.append(u**k+(1-u)*v)
            check(h)
    print('PASS scalar',float(top),flush=True)

import factorial as core
def weighted(Y,V,M,S,z,overlap):
    import subprocess
    nz,B=uniscale(z)
    nc,C=uniscale(overlap)
    T=angular.duffy(angular.outer(nz,mul(nz,nc)))
    ZZ=V*C
    d,e=angular.legendre(M)
    q,D=angular.legendre(T)
    a=[]
    for j,(x,y) in enumerate(zip(d,q)):
        a=plus(a,mul(2*j+1,x,y))
    L=lcm(*range(1,len(a)+2))
    ff=F(sum(v*(L//(i+2)) for i,v in enumerate(a)),L*e*D*ZZ)
    h=ex(S)
    h[-1]+=F(1,fact(18))
    Q=mul(z,z,overlap,overlap,h)
    bb=sum(v/F(i+1) for i,v in enumerate(Q))
    print('B lower ratio',float(ff),float(bb),float(ff*ff/bb),flush=True)
    assert bb>0 and ff**2/bb>F(7645,10**7)
def go(P,lo):
    y=times(z,1/R)
    c=[F(x,10**12) for x in json.loads((here/'rho.json').read_text())]
    probe=[F(x,10**15) for x in json.loads((here/'overlap.json').read_text())]
    W=ex(-sg)
    d=9
    def mass(p):
        a=[F(0)]*(2*max(map(sum,p))+d+3)
        for (j,),w in core.area(p,p).items():a[j+2]=F(2*w,fact(j+2)*core.scale**2)
        return r2t(a)
    a=P.copy()
    core.add(a,-1,lo)
    high=mass(P);diff=mass(a);low=mass(lo)
    positive(subtract([F(69,100)**2],mul(W,c,c,high)),'high')
    for sign in [-1,1]:
        positive(plus([2],mul(c,power([1,-1],9),sign)),'rho rest')
    positive(subtract([F(2,1000)**2],mul(W,c,c,diff)),'profile substitution')
    A0=r2t(angular.volume(y,9));B0=r2t(angular.mixed(y,9,lo))
    v=mul(W,cm(A0,mul(c,c,low),mul(-2,c,B0)))
    positive(subtract([F(371,10000)],v),'diag')
    print('diagonal ok',flush=True)
    M,Y,V=angular.angular(y,c,lo,9)
    h,a=angular.norms(M,Y,V,sg)
    print('norms',float(h),float(a),flush=True)
    assert h<F(812,10**6) and F(27072,10**6)<a<F(27078,10**6)
    weighted(Y,V,M,sg,y,probe)
def projection(P):
    W=[int(v) for v in (here/'coeff_9_16.txt').read_text().split()]
    go(P,core.orderpoly_fast(W,16,9))

