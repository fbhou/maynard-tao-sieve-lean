"""Directed enclosures for the calculations in the note, using integer arithmetic only.
An interval (l,u) means l/BASE <= x <= u/BASE. No float is used in a proof.
"""
from math import isqrt
from functools import lru_cache

BASE = 10**90
ONE = (BASE, BASE)
ZERO = (0, 0)

def rational(n, d=1):
    assert d > 0
    return n*BASE//d, -(-n*BASE//d)

def add(x, y):
    return x[0]+y[0], x[1]+y[1]

def neg(x):
    return -x[1], -x[0]

def sub(x, y):
    return x[0]-y[1], x[1]-y[0]

def mul(x, y):
    l,u=x
    v,w=y
    z=(l*v,l*w,u*v,u*w)
    return min(z)//BASE,-(-max(z)//BASE)

def scale(x, n, d=1):
    assert d > 0
    if n<0:
        return neg(scale(x,-n,d))
    return x[0]*n//d,-(-x[1]*n//d)

def recip(x):
    assert x[0]>0
    return BASE**2//x[1], -(-BASE**2//x[0])

def sqrt_iv(x):
    assert x[0]>=0
    return isqrt(x[0]*BASE), isqrt(x[1]*BASE)+1

def widen(x, e=1):
    return x[0]-e, x[1]+e

def series(z,sgn):
    """atan or atanh at |z| <= 1/2. 160 terms, error < 2^-320."""
    assert 2*max(abs(z[0]),abs(z[1]))<=BASE
    z2=scale(mul(z,z),sgn)
    a=ZERO
    for n in range(159,-1,-1):
        a=add(rational(1,2*n+1),mul(z2,a))
    return widen(mul(z,a))

PI=sub(scale(series(rational(1,5),-1),16),scale(series(rational(1,239),-1),4))
LOG2=scale(series(rational(1,3),1),2)

def log_iv(x):
    assert x[0]>0
    k=x[0].bit_length()-BASE.bit_length()
    y=scale(x,1<<max(-k,0),1<<max(k,0))
    t=mul(sub(y,ONE),recip(add(y,ONE)))
    return add(scale(series(t,1),2),scale(LOG2,k))

def atan_iv(x):
    assert x[0]>=0
    if x[0]>BASE:
        return sub(scale(PI,1,2),atan_iv(recip(x)))
    if 2*x[1]>BASE:
        y=mul(sub(x,ONE),recip(add(x,ONE)))
        return add(scale(PI,1,4),series(y,-1))
    return series(x,-1)

def euler():
    # H_N - log N - 1/(2N) <= gamma <= H_N - log N - 1/(2(N+1)).
    # Bound integral_0^1 (1-t)/((k+t)(k+1)) dt between
    # 1/(2(k+1)(k+2)) and 1/(2k(k+1)), and telescope from k=N.
    N=100000
    a=sum(BASE//j for j in range(1,N+1))
    return sub(sub((a,a+N),log_iv(rational(N))),
               (rational(1,2*(N+1))[0],rational(1,2*N)[1]))

def cmul(z,w):
    return (sub(mul(z[0],w[0]),mul(z[1],w[1])),
            add(mul(z[0],w[1]),mul(z[1],w[0])))

def cexp(z):
    h=scale(z[0],1,16384),scale(z[1],1,16384)
    assert 8*sum(max(abs(x[0]),abs(x[1])) for x in h)<=BASE
    # exp(z/2^14) through degree 64; tail <= 2*(1/8)^65/65!
    w=ONE,ZERO
    for m in range(64,0,-1):
        u,v=cmul(w,h)
        w=add(ONE,scale(u,1,m)),scale(v,1,m)
    w=widen(w[0]),widen(w[1])
    for _ in range(14):
        w=cmul(w,w)
    return w

def half_moments(rho, max_index):
    """mu_k for k=0,1/2,...,max_index/2.  Positive and negative aliases
    have a combined bound 10^-100 by the estimates of the research note.
    """
    assert rho[0]>=0 and 2*rho[1]<=BASE
    A=[ZERO]*(max_index+1)
    P=256
    for j in range(8193):
        y=scale(PI,2*j,P)
        d=add(rational(4),mul(y,y))
        il=recip(d)
        zi=(scale(il,2),neg(mul(y,il)))
        # sqrt(2+i*y)/(2+i*y) is the inverse principal square root.
        root=sqrt_iv(d)
        zr=(sqrt_iv(scale(add(root,rational(2)),1,2)),
            sqrt_iv(scale(sub(root,rational(2)),1,2)))
        zi2=cmul(zi,zr)
        w=(add(rho,scale(log_iv(d),1,2)),atan_iv(scale(y,1,2)))
        z=(rational(2),y)
        u=cmul(cexp(cmul(z,w)),zi)
        for i in range(len(A)):
            A[i]=add(A[i],scale(u[0],2 if j else 1,P))
            u=cmul(u,zi2)
    # A very conservative allowance covers truncation and periodization.
    return [widen(u,10**7) for u in A]

def display(x,places=18):
    assert places<=90
    den=10**(90-places)
    def digits(y):
        w=str(abs(y)).zfill(places+1)
        return ('-' if y<0 else '') + w[:-places]+'.'+w[-places:]
    return '['+digits(x[0]//den)+', '+digits(-(-x[1]//den))+']'

