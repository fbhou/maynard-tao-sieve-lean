"""Profile, section and scalar bounds. Integer and rational comparisons."""
from pathlib import Path
import json
import factorial as moments
from one import *
from collections import defaultdict
here=Path(__file__).resolve().parent
M=F(2460498228063402,10**15)
g=F(16,1000)
C=F(1005,1000)/g
mu=F(246049,100000)
cfg=json.loads((here/'corrections.json').read_text())
def profile():
    W=[int(a) for a in (here/'coeff_8_40.txt').read_text().split()]
    return moments.orderpoly_fast(W,40,8)
def normrad(P,d=10):
    h=r2t(radial(P))
    assert not any(h[:d])
    return r2t(h[d:])
def energy(s):
    U,Z,DZ=[normrad(p) for p in s['D']]
    assert s['M']==M and s['n']==9
    print('mass U',float(U[0]),float(value(U,1)),flush=True)
    assert F(999,1000)<=U[0]<=F(1001,1000)
    positive(subtract(U,[F(99,100)]),'mass lower')
    positive(subtract([25200],U),'mass upper')
    positive(subtract([F(8)],Z),'local error')
    E=cm(mul(U,M),DZ,mul([0]+Z,-C),[F(-6,100)])
    positive(subtract(E,mul(U,F(3,2))),'E/U')
    positive(subtract([65000],E),'E upper')
    positive(subtract(times(U,F(13,100)**2),[0]+Z),'square root residual')
    v=mul(power([1,-1],10),E)
    positive(subtract([c/2**i for i,c in enumerate(v)],[F(5,100)]),'E on half interval')
    return U,E
def axes(s,p,U):
    R=radial(s['R'])
    Y=radial(s['Y'])
    v=radial(s['deriv'])
    r2=sum(a/F(k+1) for k,a in enumerate(R))
    print('residual squared',float(r2),'axis at zero squared',float(R[0]),flush=True)
    assert r2<=F(23,10**9)**2 and R[0]<=F(22,10**8)**2
    positive(subtract(mul([1,-1],F(22,10**8)**2),R),'section residual')
    positive(subtract(mul(power([1,-1],2),F(13,10**7)**2),R),'section residual second')
    positive(subtract(mul([1,-1],36),Y),'short section')
    positive(subtract([132**2],v),'P derivative')
    pp=moments.mark(p)
    m=defaultdict(F)
    k0=defaultdict(F)
    for (i,j,k),w in moments.area(pp,pp,1,1).items():
        m[i+j,k]+=F(w,fact(k)*moments.scale**2)
        if i+j==0:k0[0,k+2]+=F(2*w,fact(k+2)*moments.scale**2)
    y=radial(m)
    positive(subtract([289],y),'p section')
    assert sum(a/F(i+1) for i,a in enumerate(y))<=13
    positive(subtract(mul(U,36),normrad(k0,9)),'section ratio')
    print('PASS: section bounds',flush=True)
def functions():
    w0=plus([1],[0]+[F(y,10**9) for y in cfg['w']])
    gs=[[F(y,10**9) for y in p] for p in cfg['gs']]
    assert len(gs)==4
    w=mul(power([1,-1],5),w0)
    assert w[0]==1
    for z in [1,-1]:
        positive(plus([2],times(w0,z)),'w')
        positive(plus([30],times(w[1:],z)),'w1')
        positive(plus([30],times(subtract(w0,[1,-3,3,-1])[1:],z)),'w2')
    h=[F(0)]
    for i,p in enumerate(gs):
        for j,q in enumerate(gs):
            h=plus(h,mul(p,q,F(fact(16)*fact(i+j),fact(17+i+j))))
    positive(subtract([1600],h),'correction energy')
    return w,[mul([0,1],power([1,-1],5),p) for p in gs]
def radial_mass(p):
    # Derivative at x of the mass on x Delta_8 equals
    # x^7 times the density polynomial below.
    P=[F(0)]*(max(map(sum,p))*2+1)
    for (j,),w in moments.area(p,p).items():
        P[j-8]+=F(w,fact(j)*moments.scale**2)
    positive(subtract([1100**2],P),'mass on smaller radii')
    positive(subtract([3100**2],[(i+8)*p for i,p in enumerate(P)]),'radial density')
    return P

