from fractions import Fraction as F
from math import comb, factorial as fact, lcm
def plus(A,B):
    z=list(A)+[0]*max(0,len(B)-len(A))
    for i,v in enumerate(B):z[i]+=v
    return z
def times(A,c):return [x*c for x in A]
def polycat(A,B):
    z=[0]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        if x:
            for j,y in enumerate(B):
                if y:z[i+j]+=x*y
    return z
def subtract(A,B):return plus(A,times(B,-1))
def mul(*args):
    h=[1]
    for p in args:
        h=polycat(h,p) if isinstance(p,(list,tuple)) else times(h,p)
    return h
def power(A,d):
    return mul(*([A]*d))
def value(A,x):
    t=0
    for p in reversed(A):t=t*x+p
    return t
def r2t(A):
    return [(-1)**i*sum(comb(j,i)*a for j,a in enumerate(A) if j>=i) for i in range(len(A))]
def uniscale(A):
    d=lcm(*(x.denominator for x in A))
    return [int(d*x) for x in A],d
def bern(A):
    a,d=uniscale(A);n=len(a)-1;w=fact(n)
    b=[x*fact(i)*fact(n-i) for i,x in enumerate(a)]
    return [sum(comb(i,j)*b[j] for j in range(i+1)) for i in range(n+1)],w*d
def bisect(B):
    v=B; a=[];b=[]
    for k in range(len(B)-1,-1,-1):
        a.append(v[0]<<k);b.append(v[-1]<<k)
        v=[x+y for x,y in zip(v,v[1:])]
    return (a,b[::-1])
def positive(A,name='',depth=20):
    b,d=bern(A)
    def rec(b,z,l,r):
        if min(b)>=0:return 0
        if not z or b[0]<0 or b[-1]<0:raise ArithmeticError((name,l,r,float(value(A,F(l))),float(value(A,F(r)))))
        x,y=bisect(b);k=(l+r)*.5
        return 1+max(rec(x,z-1,l,k),rec(y,z-1,k,r))
    return rec(b,depth,0.,1.)
def cm(*xs):
    a=[F(0)]
    for t in xs:a=plus(a,t)
    return a
def ex(z,d=20):
    return [F(z)**i/fact(i) for i in range(d+1)]
def radial(M,pow=0):
    # maps (i,k) coeff x^i*(1-x)^k to ordinary polynomial after division by (1-x)^pow
    a=[]
    for (i,k),v in M.items():
        assert k>=pow
        a=plus(a,[0]*i+times([(-1)**j*comb(k-pow,j) for j in range(k-pow+1)],v))
    return a

