"""Profile, section and scalar bounds. Integer and rational comparisons."""
from pathlib import Path
import json
import factorial as moments
from one import *
from collections import defaultdict
here=Path(__file__).resolve().parent
M=F(2262150131624596,10**15)
g=F(34,1000)
C=F(101,100)/g
mu=F(226215,100000)
cfg=json.loads((here/'corrections.json').read_text())
def profile():
    W=[int(a) for a in (here/'coeff_6_36.txt').read_text().split()]
    h=moments.height(W,6,36,52)
    print('height after elevation',float(h),flush=True)
    assert h<=4400
    return moments.orderpoly_fast(W,36,6)
def normrad(P,d=8):
    h=r2t(radial(P))
    assert not any(h[:d])
    return r2t(h[d:])
def energy(s):
    U,Z,DZ=[normrad(p) for p in s['D']]
    assert s['M']==M and s['n']==7
    print('mass U',float(U[0]),float(value(U,1)),flush=True)
    assert F(999,1000)<=U[0]<=F(1001,1000)
    positive(subtract(U,[F(99,100)]),'mass lower')
    positive(subtract([940],U),'mass upper')
    positive(subtract([F(1,2)],Z),'local error')
    E=cm(mul(U,M),DZ,mul([0]+Z,-C),[F(-5,1000)])
    positive(subtract(E,mul(U,2)),'E/U')
    positive(subtract([2200],E),'E upper')
    v=mul(power([1,-1],8),E)
    positive(subtract([c/2**i for i,c in enumerate(v)],[F(5,100)]),'E on half interval')
    return U,E
def axes(s,p,U):
    R=radial(s['R'])
    Y=radial(s['Y'])
    v=radial(s['deriv'])
    r2=sum(a/F(k+1) for k,a in enumerate(R))
    print('residual squared',float(r2),'axis at zero squared',float(R[0]),flush=True)
    assert r2<=F(9,10**9)**2 and R[0]<=F(8,10**8)**2
    positive(subtract(mul([1,-1],F(1,10**7)**2),R),'section residual')
    positive(subtract(mul(power([1,-1],2),F(1,10**6)**2),R),'section residual second')
    positive(subtract(mul([1,-1],power([F(118,1000),2],2),F(1,10**6)**2),R),'weighted residual')
    positive(subtract(mul(power([1,-1],6),36),Y),'P section')
    positive(subtract([82**2],v),'P derivative')
    pp=moments.mark(p)
    m=defaultdict(F)
    k0=defaultdict(F)
    for (i,j,k),w in moments.area(pp,pp,1,1).items():
        m[i+j,k]+=F(w,fact(k)*moments.scale**2)
        if i+j==0:k0[0,k+2]+=F(2*w,fact(k+2)*moments.scale**2)
    y=radial(m)
    positive(subtract([169],y),'p section')
    assert sum(a/F(i+1) for i,a in enumerate(y))<=10
    positive(subtract(mul(U,25),normrad(k0,7)),'section ratio')
    print('PASS: section bounds',flush=True)
def functions():
    w0=plus([1],[0]+[F(y,10**9) for y in cfg['w']])
    gs=[[F(y,10**9) for y in p] for p in cfg['gs']]
    assert len(gs)==4
    w=mul(power([1,-1],4),w0)
    assert w[0]==1
    for z in [1,-1]:
        positive(plus([2],times(w0,z)),'w')
        positive(plus([18],times(w[1:],z)),'w1')
        positive(plus([18],times(subtract(w0,[1,-2,1])[1:],z)),'w2')
    h=[F(0)]
    for i,p in enumerate(gs):
        for j,q in enumerate(gs):
            h=plus(h,mul(p,q,F(fact(12)*fact(i+j),fact(13+i+j))))
    positive(subtract([144],h),'correction energy')
    return w,[mul([0,1],power([1,-1],4),p) for p in gs]

