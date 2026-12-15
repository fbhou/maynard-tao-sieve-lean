import moments as m
from one import *
from complement6 import g
import json
cfg=json.loads((m.here/'corrections.json').read_text())
C=F(101,100)/g
def normrad(P,d=6):
    v=r2t(radial(P))
    assert not any(v[:d])
    return r2t(v[d:])
# compute the coefficients of the first partial on tensor Chebyshev cube
def sup_general(z,d,n,Qd):
    from profiles import transform,Q
    def rec(h,k):
        m=d-sum(h)
        if k==0:return [z[h]]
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

def cert_height():
    h=[int(x) for x in (m.here/'coeff_4_26.txt').read_text().split()]
    assert len(h)==len(m.tab(26,4))
    v=m.sup(dict(zip(m.tab(26,4),h)),26,4,m.scale)
    print('height',float(v),flush=True)
    assert v<200
    z=dict(zip(m.tab(26,4),h))
    d={a:26*(z[m.ord0((a[0]+1,)+a[1:])]-z[m.ord0(a)]) for a in m.ix(25,4)}
    der=sup_general(d,25,4,m.scale)
    print('partial bound',float(der),flush=True)
    assert der<1200
def cert_axis(s):
    R=radial(s['R'])
    y=radial(s['Y'])
    v=radial(s['deriv'])
    res=sum(F(a,k+1) for k,a in enumerate(R))
    print('squared residual and section at zero',float(res),float(R[0]),'sectional mass, derivative',float(y[0]),float(v[0]),flush=True)
    assert res<=F(35,10**9)**2
    positive(subtract(mul([1,-1],F(31,10**8)**2),R),'axis residual')
    positive(subtract(mul(power([1,-1],4),16),y),'axis mass')
    positive(subtract(mul(power([1,-1],3),2025),v),'axis derivative')
def energy(s):
    U,Z,DZ=[normrad(q) for q in s['D']]
    print('mass bounds',float(value(U,0)),float(value(U,1)))
    assert U[0]<F(101,100)
    positive(subtract(U,[F(99,100)]),'mass lower')
    positive(subtract([49],U),'mass upper')
    positive(subtract([F(1,4)],Z),'Z upper')
    E=cm(mul(U,m.M),DZ,mul([0]+Z,-C),[F(-2,1000)])
    positive(subtract(E,[F(15,10)]),'energy lower')
    positive(subtract([105],E),'energy upper')
    return U,E
def functions():
    w0=plus([1],[0]+[F(y,10**9) for y in cfg['w']])
    gs=[[F(y,10**9) for y in p] for p in cfg['gs']]
    assert len(gs)==4
    for z in [1,-1]:
        positive(plus([F(11,10)],times(w0,z)),'w0')
        for q,b in zip(gs,[14,150,400,540]):
            positive(plus([b],times(q,z)),'b')
    w=mul(power([1,-1],3),w0)
    assert w[0]==1
    for z in [1,-1]:
        positive(plus([13],times(w[1:],z)),'w1')
    return (w,[mul([0,1],power([1,-1],3),b) for b in gs],[F(y,10**7) for y in cfg["v"]])

