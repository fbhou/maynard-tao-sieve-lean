from one import *
from profiles import tab,den,ord0,ordpoly,load_basis,bernexact,sup,elevate,root
from pathlib import Path
import json
u=F(1845407917669992,10**15)
g=F(127,1000)
def coefficients(d=32):
    return [27*x for x in load_basis(d)]
def certify_profile():
    d,k,h=32,39,10**17
    A,B=coefficients(d),coefficients(k)
    assert len(A)==len(tab(d)) and len(B)==len(tab(k))
    def residual(v,b):
        z,y=bernexact(v,b,3,u);return sup(z,b+1,3,y*h)
    def maximum(x,b):return sup(dict(zip(tab(b),x)),b,3,h)
    F1=residual(B,k)
    F0=residual(A,d)
    c=elevate(A,d,k,3)
    y=fact(k)//fact(d)
    F2=sup({a:c[a]-v*y for a,v in zip(tab(k),B)},k,3,y*h)
    # bound derivative by Bernstein coefficients
    w=dict(zip(tab(d),A))
    dv=max(abs(w[ord0((a[0]+1,)+a[1:])]-w[a]) for a in tab(d-1))
    G0,G1=maximum(A,d),maximum(B,k)
    print("profile suprema, derivative",float(G0),float(G1),dv*d/h)
    print("profile residuals, difference:",float(F0),float(F1),float(F2))
    assert F1<=F(11,10**10) and F0<=F(1,10**7)
    assert F2<=F(4,10**7)
    assert G0<=33 and G1<=33
    assert d*dv<=520*h
def loadraw(s):
    for x in s["D"]+[s['K']]+[b for v in s['G'].values() for b in v]:
        for i in x:x[i]/=10**34
    assert s['n']==4 and s['M']==u
    return s
def normrad(P,d=5):
    v=r2t(radial(P))
    assert not any(v[:d])
    return r2t(v[d:])
def energy(s):
    U,Z,DZ=[normrad(q) for q in s['D']]
    print('mass bounds',float(value(U,0)),float(value(U,1)))
    positive(subtract(U,[F(98,100)]),'mass lower')
    positive(subtract([F(14)],U),'mass upper')
    positive(subtract([F(1,64)], [0]+Z),'Z upper')
    E=cm(mul(U,u),DZ,mul([0]+Z,-24/g),[F(-5,1000)])
    positive(subtract(E,[F(13,10)]),'energy lower')
    positive(subtract([27],E),'energy upper')
    return U,E
cfg=json.loads((root/'choice.json').read_text())
def functions():
    w0=plus([1],[0]+[F(y,10**9) for y in cfg['w']])
    gs=[[F(y,10**9) for y in p] for p in cfg['gs']]
    assert len(gs)==4
    for z in [1,-1]:
        positive(plus([1],times(w0,z)),'w0')
        for q,m in zip(gs,[16,165,430,370]):
            positive(plus([m],times(q,z)),'b')
    w=mul(power([1,-1],3),w0)
    assert w[0]==1
    for z in [1,-1]:
        positive(plus([11],times(w[1:],z)),'w1')
    return (w,[mul([0,1],power([1,-1],3),b) for b in gs],[F(y,10**7) for y in cfg["v"]])
