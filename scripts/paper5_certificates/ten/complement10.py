"""Cubic fiber bound and the angular correlation estimate."""
from energy10 import here,json
from one import *
import angular
import factorial as m0
data=json.loads((here/'normal.json').read_text())
psi=[F(k,10**9) for k in data['psi']]
z=[F(k,10**17) for k in data['z']]
sg,q,r,u,A,B,C=[F(x,10**6) for x in (1302029,1050895,409365,132924,1365588,1045392,912466)]
m=F(9997,10000)
S=F(data['W'],10**9)
rho=[F(a,10**12) for a in json.loads((here/'rho.json').read_text())]
V=[A,7*B,-7*C,-7*u]
def fiber():
    assert B>C+u and u>0 and q>r>0 and A>0 and 0<sg<F(131,100)
    assert psi[0]==1
    def dot(x,y):
        return sum(F(c,i+2) for i,c in enumerate(mul(x,y)))
    d=[1+q-r+u,r-2*u,u]
    H=[]
    den=[1];num=[0]
    for j in range(len(psi)-1):
        a=[0]*j+[1]
        for h in H:a=subtract(a,times(h,dot(a,h)/dot(h,h)))
        H.append(a)
        w=[0]+[-psi[k]*dot([0]*(k-1)+[1],a) for k in range(1,len(psi))]
        e=mul(dot(a,a),plus(d,[F((-1)**j,j+1)]))
        num=plus(mul(num,e),mul(w,w,den))
        den=mul(den,e)
    positive(subtract(mul(den,subtract([1],mul(m,ex(-sg)))),num),'fiber')
    for sign in (-1,1):
        positive(plus(mul(V,F(1,10**8)),times(subtract(mul(V,z),psi),sign)),'reciprocal')
    W=ex(sg); H=mul(W,z,z)
    nn=sum(x/(i+1) for i,x in enumerate(H))
    W[-1]+=F(1,fact(19))
    Q=mul(W,z,z)
    nn2=sum(x/(i+1) for i,x in enumerate(Q))
    print('angular normalization',float(S),float(nn),float(nn2),flush=True)
    assert F(147,1000)<S<F(149,1000)
    assert (S-F(5,10**7))**2<nn<=nn2<(S+F(5,10**7))**2
    Z=mul(W,V,z,z)
    a=sum(x/(i+1) for i,x in enumerate(Z))
    print('fiber bound',float(7*sum(W)*(a+F(2,10**6))/m),flush=True)
    assert 7*sum(W)*(a+F(2,10**6))<=m
    for j in (1,9):
        v=cm([F(14225,10**4)], [0,-q,r*(1-F(1,j)),-u*(1-F(1,j))**2])
        positive(subtract(mul(ex(sg),v),[A,B,-C/j,-u/(j*j)]),'cubic')
    print('PASS: cubic scalar majorant',flush=True)
def profile_mass(p):
    v=[F(0)]*(2*max(map(sum,p))+11)
    for (k,),w in m0.area(p,p).items():
        v[k+2]+=F(2*w,fact(k+2)*m0.scale**2)
    return r2t(v)
def checks(P,U):
    W=ex(-sg)
    c=rho
    y=times(z,1/S)
    l=list(map(int,(here/'coeff_8_14.txt').read_text().split()))
    p=m0.orderpoly_fast(l,14,8)
    high=mul(U,power([1,-1],10))
    low=profile_mass(p)
    v=P.copy();m0.add(v,-1,p)
    diff=profile_mass(v)
    positive(subtract([F(2,1000)**2],mul(W,c,c,diff)),'difference of profiles')
    positive(subtract([F(7,10)**2],mul(W,c,c,high)),'coefficient cost')
    for sign in (1,-1):
        positive(plus([2],mul(c,power([1,-1],8),sign)),'radius coefficient')
    A0=r2t(angular.volume(y,8));B0=r2t(angular.mixed(y,8,p))
    v=mul(W,cm(A0,mul(c,c,low),mul(-2,c,B0)))
    positive(subtract([F(28,1000)],v),'angle diagonal')
    print('PASS: diagonal and replacement in angular operator',flush=True)
    M,Y,V=angular.angular(y,c,p,8)
    h,a=angular.norms(M,Y,V,sg)
    assert h<F(48,100000) and a>F(208,10000)
    print('PASS: angular kernel',flush=True)

