"""Compression of a normalized piecewise polynomial integral kernel."""
from fractions import Fraction as Q
from math import factorial as F, lcm
from one import mul,power
from kernels import scaled

def compress(hi,lo,E,a,D):
    # The normalized probes are sqrt(e(s)) s^i for 0<=i<=D, with
    # e(s)=s(1-s)^a E(s).  First build their two Gram matrices.
    e=mul([0,1],power([1,-1],a),E)
    q=[sum(Q(x,i+l+1) for l,x in enumerate(e)) for i in range(2*D+1)]
    G=[[q[i+j] for i in range(D+1)] for j in range(D+1)]
    H,Z=scaled(hi)
    K0={a:lo.get(a,0)-hi.get(a,0) for a in set(lo)|set(hi)}
    K,z=scaled({a:c for a,c in K0.items() if c})
    assert all(K.get((j,i))==p for (i,j),p in K.items())
    L=max(i+j for i,j in set(H)|set(K))+2*D+2
    B=lcm(*range(1,L+1))
    I=[0]+[B//i for i in range(1,L+1)]
    W=[F(i) for i in range(L+1)]
    J=[W[-1]//x for x in W]
    A=[[0]*(D+1) for j in range(D+1)]
    for i in range(D+1):
        for j in range(i+1):
            x=sum(c*(I[b+i+1]+I[b+j+1])*I[b+a+i+j+2] for (a,b),c in H.items())
            y=sum(c*W[a+i]*W[b+j]*J[a+b+i+j+2] for (a,b),c in K.items())
            A[i][j]=A[j][i]=Q(x,Z*B*B)+Q(y,z*W[-1])
    return G,A

def ints(M):
    d=lcm(*(x.denominator for v in M for x in v))
    return [[x.numerator*(d//x.denominator) for x in v] for v in M],d

def lower_det(M):
    # Check Sylvester's criterion by fraction-free elimination.
    V=[list(v) for v in M]
    b=1
    for i in range(len(V)):
        p=V[i][i]
        if p<=0:return False
        for j in range(i+1,len(V)):
            for k in range(i+1,len(V)):
                r=p*V[j][k]-V[j][i]*V[i][k]
                assert r%b==0
                V[j][k]=r//b
        b=p
    return True

def product(x,y):
    return x[0]*y[0],x[1]*y[0]+x[0]*y[1],x[2]*y[0]+x[1]*y[1]+x[0]*y[2]
def subprod(x,y,z,w,b):
    u=product(x,y);v=product(z,w)
    a=u[0]-v[0]
    assert a%b[0]==0
    r=a//b[0]
    a=u[1]-v[1]-r*b[1]
    assert a%b[0]==0
    s=a//b[0]
    a=u[2]-v[2]-r*b[2]-s*b[1]
    assert a%b[0]==0
    return r,s,a//b[0]
def trace2(G,A):
    # First three coefficients of det(G+tA), computed modulo t^3.
    N=len(G)
    V=[[(G[i][j],A[i][j],0) for i in range(N)] for j in range(N)]
    b=(1,0,0)
    for i in range(N):
        p=V[i][i]
        assert p[0]>0
        for j in range(i+1,N):
            for k in range(j,N):
                V[j][k]=V[k][j]=subprod(p,V[j][k],V[j][i],V[i][k],b)
        b=p
    a,b,c=p
    return Q(b*b-2*a*c,a*a)
def test(G,A,upper):
    H,r=ints(G);T,s=ints(A)
    y=upper.numerator*s
    z=upper.denominator*r
    U=[[y*p-z*q for p,q in zip(a,b)] for a,b in zip(H,T)]
    assert lower_det(U)
    return trace2(H,T)*Q(r*r,s*s)

