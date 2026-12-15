import json
from one import *
from pathlib import Path
from math import factorial,prod

here=Path(__file__).resolve().parent
D=json.loads((here/'normal.json').read_text())
sg=F(D['sg'],10**9);A=F(D['A'],10**9);q=[F(x,10**12) for x in D['q']];w=[F(x,10**12) for x in D['w']]
n=11
v=[A]+times(w,n-2)
psi=[F(x,10**12) for x in D['psi']]
m=F(999775,1000000)
z=[F(x,10**20) for x in D['z']]
R=F(D['S'],10**10)
def fibers():
    positive(w,'w');positive(q,'q');positive(subtract([F(135,100)],w),'w upper')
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
    assert F(118,1000)<R<F(119,1000)
    assert (R-F(5,10**7))**2<nn<=nn2<(R+F(5,10**7))**2
    Z=mul(W,v,z,z)
    a=sum(x/(i+1) for i,x in enumerate(Z))
    print('fiber bound',float((n-2)*sum(W)*(a+F(2,10**6))/m),flush=True)
    assert (n-2)*sum(W)*(a+F(2,10**6))<=m
def fall(v,k):return prod(v-j for j in range(k))
def scalar(n=11,degree=14,top=F(160255,100000)):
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

