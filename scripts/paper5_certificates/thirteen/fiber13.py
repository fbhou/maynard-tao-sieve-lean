"""Fiber comparison for dimension thirteen with one radial factor."""
from pathlib import Path
from one import *
import json
here=Path(__file__).resolve().parent
cfg=json.loads((here/'normal.json').read_text())
sg=F(cfg['sg'],10**9);A=F(cfg['A'],10**9)
R=F(cfg['S'],10**12);c=F(16595,10000)
r=[F(x,10**9) for x in cfg['r']]
z=[F(x,10**14) for x in cfg['z']]
base=12
def lift_x(a):
    # X=1-b(1-u)
    return [[x*comb(i,k)*(-1)**k for k in range(i+1)] for i,x in enumerate(r2t(a))]
def p_add(*args):
    out=[[] for i in range(max(len(x) for x in args))]
    for v in args:
        for i,row in enumerate(v):out[i]=plus(out[i],row)
    return out
def p_mul(a,b):
    out=[[] for _ in range(len(a)+len(b)-1)]
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            if len(v) and len(w):out[i+j]=plus(out[i+j],mul(v,w))
    return out
def p_scale(a,e):return [times(v,e) for v in a]
def corner(a):
    # L f=(1/u) integral_{1-u}^1 f(v)dv
    return [[(-1)**k*sum(x*F(comb(i+1,k+1),i+1) for i,x in enumerate(row) if i>=k)
             for k in range(len(row))] for row in a]
def wdot(a,b):
    # Integrate product against u du with integer numerators.
    xa,da=uniscale(sum(a,[]));xb,db=uniscale(sum(b,[]))
    n=max(map(len,a));m=max(map(len,b))
    e=lcm(*range(1,n+m+2))
    t=[e//(i+2) for i in range(n+m)]
    A=[[int(x*da) for x in row] for row in a]
    B=[[int(x*db) for x in row] for row in b]
    H=[[sum(x*t[k+j] for j,x in enumerate(row)) for k in range(n)] for row in B]
    r=[0]*(len(A)+len(B)-1)
    for i,row in enumerate(A):
        for j,col in enumerate(H):r[i+j]+=sum(x*y for x,y in zip(row,col))
    return [F(x,e*da*db) for x in r]
def fibers():
    assert 0<sg<F(124,100) and 0<A<c and z[0]==r[0]==1
    positive(r);positive(subtract([1],r))
    lower=ex(sg)
    upper=lower.copy();upper[-1]+=F(1,fact(18))
    ns=[sum(x*F(1,i+1) for i,x in enumerate(mul(z,z,v))) for v in (lower,upper)]
    print('normalization',float(R),float(ns[0]),float(ns[1]),flush=True)
    assert F(166,1000)<R<F(167,1000)
    assert (R-F(1,10**11))**2<=ns[0]<=ns[1]<=(R+F(1,10**11))**2
    d=cm([c],mul(r,r,ex(-sg,14),-A),times(power([1,-1],base),A-c))
    assert d[0]==0
    d=plus([F(1)],d[1:])
    positive(subtract(d,[F(23,10)]),'multiplier')
    # q_b=(r(1-b)-r(X) z(bu))/u
    Z=[[0]*i+[x] for i,x in enumerate(z)]
    num=p_add([[v] for v in r2t(r)],p_scale(p_mul(lift_x(r),Z),-1))
    assert not any(row[0] for row in num)
    q=[row[1:] for row in num]
    W=[[F(x,10**12) for x in row] for row in cfg['trial']]
    MW=p_add(p_mul(lift_x(d),W),corner(W))
    E=p_add(q,p_scale(MW,-1))
    cost=cm(times(wdot(W,q),2),times(wdot(W,MW),-1),times(wdot(E,E),F(5,9)))
    rhs=cm(mul(r2t(r),r2t(r)),times(r2t(upper),-10*ns[1]/A))
    margin=subtract(rhs,cost)
    depth=positive(margin,'fiber bound')
    print('PASS scalar',float(c),'subdivision depth',depth,flush=True)
    return margin
if __name__=='__main__':fibers()

