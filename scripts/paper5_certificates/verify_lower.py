"""Reproduce the lower certificate with Python 3 (standard library).
Run 'python -B verify_lower.py' without optimization.
"""
from fractions import Fraction
from math import factorial
from collections import Counter
from pathlib import Path
from itertools import combinations
from functools import lru_cache
import json
import sys
from moment_enclosures import (BASE, ONE, ZERO, PI, LOG2, add, sub, mul, scale,
    recip, sqrt_iv, rational, display, half_moments, euler)
cache=lru_cache(maxsize=None)
@cache
def sublists(p,first=False):
    # Keep tagged positions during enumeration, then collect equal outcomes.
    out=Counter()
    start=int(first)
    for k in range(start,len(p)+1):
        for chosen in combinations(range(start,len(p)),k-start):
            out[tuple(p[i] for i in range(start,len(p)) if i not in chosen)]+=1
    return tuple(out.items())

@cache
def partitions(p):
    # group set partitions by D, sum their integer multiplicities
    if not p:return ((0,1),)
    ans=Counter()
    for rest,count in sublists(p,True):
        d=sum(p)-sum(rest)
        for degree,m in partitions(rest):
            ans[degree+d-1]+=m*factorial(d-2)*count
    return tuple(ans.items())

@cache
def harm(i):
    # psi(i/2+1) + Euler's constant
    if i==0:return ZERO
    if i==1:return sub(rational(2),scale(LOG2,2))
    return add(harm(i-2),rational(2,i))

@cache
def ga(i):
    if i==0:return ONE
    if i==1:return scale(sqrt_iv(PI),1,2)
    return scale(ga(i-2),i,2)

@cache
def beta(i,d):
    b=Fraction(1,d)
    for k in range(1,d+1):b*=Fraction(2*k,i+2*k)
    return b.numerator,b.denominator

def forms(b,mu):
    @cache
    def moment(i,p):
        g=w=ZERO
        for d,c in partitions(p):
            j=i+2*d
            g=add(g,scale(mu[j],c))
            w=add(w,scale(mu[j+2],(j+2)*c,2))
        return mul(ga(i),g),mul(ga(i),w)
    def extra(i,j,p,q):
        s=ZERO
        for rest,count in sublists(p):
            d=sum(p)-sum(rest)
            if d==0:continue
            u,v=beta(i,d)
            a=moment(i+j+2*d,tuple(sorted(rest+q)))[0]
            s=add(s,scale(a,u*count,v))
        return s
    den=num=ZERO
    for l,(i,p,t) in enumerate(b):
        for k,(j,q,u) in enumerate(b[:l+1]):
            g,w=moment(i+j,tuple(sorted(p+q)))
            m=sub(scale(harm(i+j),2),add(harm(i),harm(j)))
            z=sub(mul(g,m),scale(w,2))
            z=add(z,add(extra(i,j,p,q),extra(j,i,q,p)))
            factor=t*u*(1 if k==l else 2)
            den=add(den,scale(g,factor))
            num=add(num,scale(z,factor))
    return den,num

def verify(filename):
    trial=json.loads(Path(filename).read_text())
    b=[(i,tuple(p),v) for i,p,v in trial['terms']]
    for i,p,v in b:
        assert isinstance(i,int) and i>=0 and isinstance(v,int)
        assert all(isinstance(j,int) and j>=2 for j in p)
    maxind=2*max(i+2*sum(p) for i,p,v in b)+2
    rho=rational(*trial['rho'])
    print('Terms:',len(b),'rho:',display(rho),flush=True)
    mu=half_moments(rho,maxind)
    print('mu(0):',display(mu[0],25),'  last:',display(mu[maxind],35),flush=True)
    den,num=forms(b,mu)
    assert den[0]>0
    print('Squared norm divided by 10^52:',display(scale(den,1,10**52)))
    # Divide integers at the end; rounding the reciprocal of a huge
    # denominator in fixed precision would be wasteful.
    assert num[1]<0
    q=(BASE*num[0]//den[0],-(-BASE*num[1]//den[1]))
    out=add(sub(add(rational(2),rho),euler()),q)
    print('Lower trial interval:',display(out,15))
    assert out[0]*1000000 > -260869*BASE
    print('Certified strict lower bound c > -260869/1000000.')

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run with assertions enabled.")
    verify(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('trial.json'))
