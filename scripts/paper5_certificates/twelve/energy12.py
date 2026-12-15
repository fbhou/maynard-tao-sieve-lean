"""Profile, section and scalar bounds. Integer and rational comparisons."""
from pathlib import Path
import json
import factorial as moments
from one import *
from collections import defaultdict
here=Path(__file__).resolve().parent
M=F(2623218672608262,10**15)
g=F(12,1000)
C=F(1005,1000)/g
mu=F(262321,100000)
cfg=json.loads((here/'corrections.json').read_text())
def profile():
    W=[int(a) for a in (here/'coeff_10_44.txt').read_text().split()]
    return moments.orderpoly_fast(W,44,10)
def normrad(P,d=12):
    h=r2t(radial(P))
    assert not any(h[:d])
    return r2t(h[d:])
def energy(s):
    U,Z,DZ=[normrad(p) for p in s['D']]
    assert s['M']==M and s['n']==11
    print('mass U',float(U[0]),float(value(U,1)),flush=True)
    assert F(999,1000)<=U[0]<=F(1001,1000)
    positive(subtract(U,[F(99,100)]),'mass lower')
    positive(subtract([826000],U),'mass upper')
    positive(subtract(U,Z),'local error')
    E=cm(mul(U,M),DZ,mul([0]+Z,-C),times(U,-F(1,100)))
    positive(subtract(E,mul(U,F(77,100))),'E/U')
    positive(subtract([2200000],E),'E upper')
    positive(subtract(times(U,F(15,100)**2),[0]+Z),'square root residual')
    v=mul(power([1,-1],12),E)
    positive(subtract([c/2**i for i,c in enumerate(v)],[F(39,1000)]),'E on half interval')
    return U,E
def axes(s,p,U):
    R=radial(s['R'])
    Y=radial(s['Y'])
    v=radial(s['deriv'])
    r2=sum(a/F(k+1) for k,a in enumerate(R))
    print('residual squared',float(r2),'axis at zero squared',float(R[0]),flush=True)
    assert r2<=F(36,10**9)**2 and R[0]<=F(37,10**8)**2
    positive(subtract(mul([1,-1],F(37,10**8)**2),R),'section residual')
    positive(subtract(mul(power([1,-1],2),F(14,10**7)**2),R),'section residual second')
    positive(subtract(mul([1,-1],36),Y),'short section')
    positive(subtract([193**2],v),'P derivative')
    pp=moments.mark(p)
    m=defaultdict(F)
    k0=defaultdict(F)
    for (i,j,k),w in moments.area(pp,pp,1,1).items():
        m[i+j,k]+=F(w,fact(k)*moments.scale**2)
        if i+j==0:k0[0,k+2]+=F(2*w,fact(k+2)*moments.scale**2)
    y=radial(m)
    positive(subtract([22**2],y),'p section')
    assert sum(a/F(i+1) for i,a in enumerate(y))<=15
    positive(subtract(mul(U,36),normrad(k0,11)),'section ratio')
    print('PASS: section bounds',flush=True)
def functions(U):
    w0=plus([1],[0]+[F(y,10**9) for y in cfg['w']])
    gs=[[F(y,10**9) for y in p] for p in cfg['gs']]
    assert len(gs)==4
    w=mul(power([1,-1],6),w0)
    assert w[0]==1
    for z in [1,-1]:
        positive(plus([36],times(w0,z)),'w')
        positive(plus([36],times(w[1:],z)),'w1')
        positive(plus([36],times(subtract(w0,[1,-4,6,-4,1])[1:],z)),'w2')
    positive(subtract(times(U,F(11,10)**2),mul(w0,w0)),'normalized w')
    h=[F(0)]
    for i,p in enumerate(gs):
        for j,q in enumerate(gs):
            h=plus(h,mul(p,q,F(fact(20)*fact(i+j),fact(21+i+j))))
    positive(subtract([2500],h),'correction energy')
    return w,[mul([0,1],power([1,-1],6),p) for p in gs]
def radial_mass(p,U):
    # Compare both radial polynomials directly with the section mass.
    A={}
    for (j,),w in moments.area(p,p).items():
        A[0,j]=F(w,fact(j)*moments.scale**2)
    v=radial(A,10)
    t=radial({a:a[1]*c for a,c in A.items()},10)
    positive(subtract(times(U,81),v),'mass on smaller radii')
    positive(subtract(times(U,676),t),'radial density')
