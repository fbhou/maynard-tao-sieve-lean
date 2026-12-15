"""Rational projection comparison for the normal directions."""
from energy9 import here,json
from one import *
from collections import Counter
from math import prod
data=json.loads((here/'normal.json').read_text())
psi=[F(k,10**9) for k in data['psi']]
z=[F(k,10**17) for k in data['z']]
sg,q,r,u,A,B,C=[F(x,10**6) for x in (1181667,935555,631021,349672,1227386,1008020,658346)]
m=F(9997,10000)
N=F(3154,100000)
g=F(161,10000)
angle=[F(2313,100000),F(136,10000),-F(117,10000)]
V=[A,6*B,-6*C,-6*u]
def mult(a):return fact(len(a))//prod(fact(i) for i in Counter(a).values())
def volume(z,d):
    c,r=uniscale(z)
    coeff=power([y*fact(i) for i,y in enumerate(mul(c,c))],d)
    return [F(x,r**(2*d)*fact(k+d)) for k,x in enumerate(coeff)]
def mixed(z,d,P,scale=10**16):
    c,r=uniscale(z)
    t={a:[x*mult(a)] for a,x in P.items()}
    for u in range(d):
        g={}
        for a,p in t.items():
            i=a[-1]
            b=a[:-1]
            w=mul(p,[v*fact(i+j) for j,v in enumerate(c)])
            g[b]=plus(g.get(b,[]),[0]*i+w)
        t=g
    return [F(x,scale*r**d*fact(i+d+1)) for i,x in enumerate(t[()])]

def fiber():
    assert B>C+u and u>0 and q>r>0 and A>0 and 0<sg<F(12,10)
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
        positive(plus(mul(V,F(1,10**7)),times(subtract(mul(V,z),psi),sign)),'reciprocal')
    W=ex(sg); H=mul(W,z,z)
    nn=sum(x/(i+1) for i,x in enumerate(H))
    print('N lower approximation',float(nn),flush=True)
    assert F(31541,10**6)<nn<F(32,1000)
    W[-1]+=F(1,fact(19))
    Z=mul(W,V,z,z)
    a=sum(x/(i+1) for i,x in enumerate(Z))
    # Replacing z by psi/V costs at most 2e-6 in the integral.
    print('fiber integral bound',float(6*sum(W)*(a+F(2,10**6))/m),flush=True)
    assert 6*sum(W)*(a+F(2,10**6))<=m
def projection(U,p):
    a=r2t(volume(z,7))
    b=r2t(mixed(z,7,p))
    left=mul(power([1,-1],7),subtract(mul(a,U),mul(b,b)))
    right=mul(subtract(angle,[F(1,10000)]),U,ex(sg),N**7)
    positive(subtract(right,left),'angle')
    for j in (1,8):
        # y=x^2/j, synthetic third moment x^3/j^2
        w0=[A,B,-C/j,-u/(j*j)]
        w1=[8*angle[0],angle[1],angle[2]/j]
        v=cm([F(136675,10**5)-g],[0,-q,r*(1-F(1,j)),-u*(1-F(1,j))**2],mul(w1,-A/6))
        positive(subtract(mul(ex(sg),v),w0),'coercive')
    print('PASS: angle and coercivity',float(g),flush=True)

