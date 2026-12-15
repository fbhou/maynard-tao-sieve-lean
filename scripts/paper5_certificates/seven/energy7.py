"""Profile, section and scalar bounds. Integer and rational comparisons."""
from pathlib import Path
import json
import factorial as moments
from one import *
from collections import defaultdict
here=Path(__file__).resolve().parent
M=F(2143742606561104,10**15)
g=F(663,10**4)
C=F(1001,1000)/g
cfg=json.loads((here/'corrections.json').read_text())
def profile():
    W=[int(a) for a in (here/'coeff_5_30.txt').read_text().split()]
    h=moments.height(W,5,30,37)
    print('height after elevation',float(h),flush=True)
    assert h<=711
    return moments.orderpoly(W,30,5)
def normrad(P,d=7):
    h=r2t(radial(P))
    assert not any(h[:d])
    return r2t(h[d:])
def energy(s):
    U,Z,DZ=[normrad(p) for p in s['D']]
    assert s['M']==M and s['n']==6
    print('mass U',float(U[0]),float(value(U,1)),flush=True)
    assert F(999,1000)<=U[0]<=F(1001,1000)
    positive(subtract(U,[F(99,100)]),'mass lower')
    positive(subtract([202],U),'mass upper')
    positive(subtract([F(1,4)],Z),'local error')
    E=cm(mul(U,M),DZ,mul([0]+Z,-C),[F(-2,1000)])
    positive(subtract(E,mul(U,2)),'E/U')
    positive(subtract([435],E),'E upper')
    v=mul(power([1,-1],7),E)
    positive(subtract([c/2**i for i,c in enumerate(v)],[F(9,100)]),'E on half interval')
    return U,E
def axes(s,p,U):
    R=radial(s['R'])
    Y=radial(s['Y'])
    v=radial(s['deriv'])
    r2=sum(a/F(k+1) for k,a in enumerate(R))
    print('residual squared',float(r2),'axis at zero squared',float(R[0]),flush=True)
    assert r2<=F(26,10**9)**2 and R[0]<=F(23,10**8)**2
    positive(subtract(mul([1,-1],F(13,10**7)**2),R),'section residual')
    positive(subtract(mul(power([1,-1],2),F(2,10**6)**2),R),'section residual second')
    positive(subtract(mul([1,-1],power([F(136,1000),2],2),F(2,10**6)**2),R),'weighted residual')
    positive(subtract(mul(power([1,-1],5),F(42,10)**2),Y),'P section')
    positive(subtract([61**2],v),'P derivative')
    pp=moments.mark(p)
    m=defaultdict(F)
    k0=defaultdict(F)
    for (i,j,k),w in moments.area(pp,pp,1,1).items():
        m[i+j,k]+=F(w,fact(k)*moments.scale**2)
        if i+j==0:k0[0,k+2]+=F(2*w,fact(k+2)*moments.scale**2)
    y=radial(m)
    positive(subtract([121],y),'p section')
    assert sum(a/F(i+1) for i,a in enumerate(y))<=9
    positive(subtract(mul(U,25),normrad(k0,6)),'section ratio')
    print('PASS: section bounds',flush=True)
def functions():
    w0=plus([1],[0]+[F(y,10**9) for y in cfg['w']])
    gs=[[F(y,10**9) for y in p] for p in cfg['gs']]
    assert len(gs)==4
    w=mul(power([1,-1],4),w0)
    assert w[0]==1
    for z in [1,-1]:
        positive(plus([F(13,10)],times(w0,z)),'w')
        positive(plus([15],times(w[1:],z)),'w1')
        positive(plus([15],times(subtract(w0,[1,-1])[1:],z)),'w2')
    h=[F(0)]
    for i,p in enumerate(gs):
        for j,q in enumerate(gs):
            h=plus(h,mul(p,q,F(fact(10)*fact(i+j),fact(11+i+j))))
    positive(subtract([100],h),'correction energy')
    return w,[mul([0,1],power([1,-1],4),p) for p in gs],[F(y,10**7) for y in cfg['v']]

