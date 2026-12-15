# Exact coefficients for auxiliary directions, including projections against a section.
import factorial as m
from fractions import Fraction as Q

from collections import Counter,defaultdict
from math import factorial as F, comb,prod

from functools import lru_cache
cache=lru_cache(maxsize=None)
@cache
def basis(n,d):
    return sorted(m.indices(n,d),key=lambda a:(sum(a),a))
def mult(a):
    return F(len(a))//prod(F(k) for k in Counter(a).values())
def mark(a):
    for i,t in enumerate(a):
        if i and t==a[i-1]:continue
        yield t,a[:i]+a[i+1:]
def moments(P,D):
    # coefficients indexed by symmetric sorted exponents, return
    # all T_a(j) = sum_{|b|=j} (a+b)!/a! c_b for |a|<=D
    n=len(next(iter(P)))
    d=max(map(sum,P))
    # F_g(j)=sum_{|b|=j} binom(b,g)b! c_b
    A={}
    Fg={}
    for b in reversed(basis(n,d)):
        k=sum(b)
        v=[0]*(d+1)
        v[k]=m.den(b)*P.get(b,0)
        if k<d:
            for i,h in enumerate(b):
                g=tuple(sorted(b[:i]+(h+1,)+b[i+1:]))
                for j,x in enumerate(Fg[g]):
                    v[j]+=(h+1)*x
            for j in range(k+1,d+1):
                assert v[j]%(j-k)==0
                v[j]//=j-k
        Fg[b]=v
    # Sum over g<=a by grouping according to the excess |a|-|g|
    # Exact directional binomial transform by recurrence
    layer=defaultdict(dict)
    for a in basis(n,D):
        out=[0]*(d+1)
        for t in range(sum(a)+1):
            if not t:
                u=Fg.get(a,[0]*(d+1))
            else:
                u=[0]*(d+1)
                for i,h in enumerate(a):
                    if h:
                        g=tuple(sorted(a[:i]+(h-1,)+a[i+1:]))
                        for j,x in enumerate(layer[g][t-1]):
                            u[j]+=h*x
                for j in range(d+1):
                    assert u[j]%t==0
                    u[j]//=t
            layer[a][t]=u
            for j,x in enumerate(u):out[j]+=x
        A[a]=out
    return A
def polypair(A,n,d,B0=False):
    # columns against each (n var) Bernstein sum orbit.
    # F=sum_t q(t) v(t), q=l p for H or q=(1-t)^(n-1) B0
    # return (i, a, c_m) for each term c_m t^i (1-t)^(a+m)
    shifts=n-1 if B0 else 0
    extra=0 if B0 else 1
    for b in basis(n,d):
        l=d-sum(b)
        v=[]
        for i,a in mark(b):
            p=d-i+n-1+extra
            T=mult(a)*(F(d)//F(i))*(l+1 if extra else 1)
            v.append((i,p+shifts,T,p,A[a]))
        yield v
@cache
def base_ops(n,d):
    # return list of triples A and elevation E Bernstein matrices
    ix={a:i for i,a in enumerate(basis(n,d))}
    B=[];E=[]
    for j,a in enumerate(basis(n,d+1)):
        s=d+1-sum(a)
        r=defaultdict(int);v=defaultdict(int)
        if s:r[ix[a]]+=s;v[ix[a]]+=s
        for i,y in enumerate(a):
            if y:v[ix[tuple(sorted(a[:i]+(y-1,)+a[i+1:]))]]+=y
            for l in range(s):
                r[ix[tuple(sorted(a[:i]+(l,)+a[i+1:]))]]+=1
        B.append(dict(r));E.append(dict(v))
    return B,E

# List representation (integer coefficients, positive common denominator).
from one import mul,plus,subtract,power,times,positive,r2t
from math import lcm
def integrate(p):return sum(Q(x,i+1) for i,x in enumerate(p))
@cache
def bsum(a,b):
    # sum of componentwise binomial products over distinct permutations of b
    if not a:return 1
    return sum(comb(a[0]+v,v)*bsum(a[1:],c) for v,c in mark(b))
@cache
def gram(n,d):
    I=basis(n,d)
    G=[]
    for a in I:
        t=d-sum(a)
        G.append([mult(a)*comb(t+d-sum(b),t)*bsum(a,b) for b in I])
    assert all(G[i][j]==G[j][i] for i in range(len(I)) for j in range(i))
    bsum.cache_clear()
    return G
@cache
def projected(n,d,y):
    return [sum(g*t for g,t in zip(w,y)) for w in gram(n,d)]
def form(n,d,u,v):
    x,r=u;y,s=v
    a=sum(i*j for i,j in zip(x,projected(n,d,tuple(y))))
    return Q(a*F(d)**2,r*s*F(2*d+n))
def mv(A,u):return [sum(x*u[i] for i,x in row.items()) for row in A]
def step(n,d,c,u):
    B,E=base_ops(n,d)
    x,r=u;a=c.numerator;b=c.denominator
    return [a*i-b*j for i,j in zip(mv(E,x),mv(B,x))],r*(d+1)*b
def lift(n,d,u):
    _,E=base_ops(n,d)
    return mv(E,u[0]),u[1]*(d+1)
def pairing(n,d,T,u,correction=False):
    # Output the polynomial in t for one marked position.
    A,scale=T
    I=basis(n,d);x,den=u
    assert len(x)==len(I)
    size=d+n+len(next(iter(A.values())))
    W=F(size)
    K=[W//F(i) for i in range(size+1)]
    out=[[0]*(size+n+1) for i in range(d+1)]
    for w,L in zip(x,polypair(A,n,d,correction)):
        for i,r,c,p,z in L:
            for j,k in enumerate(z):out[i][r+j]+=w*c*k*K[p+j]
    h=[0]
    for i,s in enumerate(out):
        if any(s):h=plus(h,[0]*i+r2t(s))
    while h and not h[-1]:h.pop()
    return [Q(v,W*den*scale) for v in h]
def divide(r,k):
    a=r2t(r)
    assert not any(a[:k])
    return r2t(a[k:])
def raw_residual(p,mu):
    # Compute (mu-B)P on the face directly.
    P=m.mult_l(p,0)
    Q0,q=m.integral_step(p)
    b0={a[1:]:x for a,x in Q0.items() if not a[0]}
    z=q*mu.denominator
    v={}
    m.add(v,mu.numerator*q,P)
    m.add(v,-z,m.mult_l(P,0))
    m.add(v,-mu.denominator,b0)
    return m.simple(v),z
def corrections(p,M,U,J,w,gs,n,d,duals,g,mu,penalty,height,projection_error=Q(1,10**12)):
    # The Gram matrix checked below dominates the cost of the finite family.
    positive(subtract(mul(U,J),[1]),'mass inverse')
    b0,z=raw_residual(p,M)
    RP=(moments(p,d+2),m.scale)
    RB=(moments(b0,d+1),m.scale*z)
    vectors=[];functions=[]
    for a in duals:
        assert len(a)==len(basis(n,d)) and all(isinstance(i,int) for i in a)
        v=(a,10**6)
        t=lift(n,d,v)
        u=step(n,d,mu-g,v)
        Du=step(n,d+1,M,u)
        h=pairing(n,d,RP,v)
        vectors.append((u,t,divide(h,n)))
        ru=pairing(n,d+1,RP,u)
        B=pairing(n,d+1,RB,u,True)
        H=subtract(plus(B,[0]+times(ru,M)),pairing(n,d+2,RP,Du))
        H=subtract(H,times(w,H[0]))
        for j,b in enumerate(gs):
            H=subtract(H,times(b,integrate([0]*j+ru)))
        H=times(H,n)
        assert H[0]==0
        functions.append(H)
    def dot(a,b):
        u,t,h=a;v,q,k=b
        y=integrate(mul(h,k,J,power([1,-1],n-1)))
        return form(n,d+1,u,v)+g*(form(n,d+1,t,v)+n*penalty*(y+projection_error*form(n,d+1,t,q)))
    cap=[]
    for i,a in enumerate(vectors):
        row=[dot(a,b) for b in vectors]
        cap.append(row[i]+sum(abs(t) for j,t in enumerate(row) if j!=i))
    print('Gram row bounds',[round(float(x),7) for x in cap],flush=True)
    assert max(cap)<=height
    return functions
