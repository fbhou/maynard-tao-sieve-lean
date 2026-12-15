from one import *
from collections import defaultdict,Counter
from math import prod
from pathlib import Path
import os,time,subprocess
import factorial as m
def mult(a):return fact(len(a))//prod(fact(i) for i in Counter(a).values())
from fiber13 import r as radius
def factor(p,prior):
    # Multiply the integrand by r(1-slack) or its square.
    h=r2t(radius)
    if prior==0:h=mul(h,h)
    out=[F(0)]*(len(p)+len(h)-1)
    for i,x in enumerate(p):
        for k,y in enumerate(h):
            out[i+k]+=x*y*F(fact(i)*fact(k+prior),fact(i+k))
    return out
def volume(z,d):
    c,r=uniscale(z)
    v=power([y*fact(i) for i,y in enumerate(mul(c,c))],d)
    return factor([F(0)]*d+[F(x,r**(2*d)*fact(k+d)) for k,x in enumerate(v)],0)
def mixed(z,d,P,scale=10**16):
    c,r=uniscale(z)
    t={a:[x*mult(a)] for a,x in P.items()}
    for u in range(d):
        g={}
        for a,p in t.items():
            i=a[-1]
            b=a[:-1]
            w=mul(p,[v*fact(i+j) for j,v in enumerate(c)])
            g[b]=plus(g.get(b,[]),[0]*i+w)
        t=g
    return factor([F(0)]*(d+1)+[F(x,scale*r**d*fact(i+d+1)) for i,x in enumerate(t[()])],1)
def duffy(S):
    # S[(i,j)]=coefficient of s^i t^j.
    # Rows correspond to y^k after s=xy and t=x(1-y).
    D=max(i+j for i,j in S)
    A=[[0]*(D+1) for _ in range(D+1)]
    for (i,j),v in S.items():
        for k in range(j+1):
            A[i+k][i+j]+=v*(-1)**k*comb(j,k)
    return A
def outer(A,B):
    return {(i,j):x*y for i,x in enumerate(A) for j,y in enumerate(B) if x and y}
def addmat(A,B):
    while len(A)<len(B):A.append([])
    for i,row in enumerate(B):A[i]=plus(A[i],row)
def attach(S,R):
    # S integer exterior powers, R rational radial polynomial in 1-x.
    b,d=uniscale(R)
    r=r2t(b)
    return [[F(v,d) for v in mul(u,r)] for u in duffy(S)]
def angular(z,c,p,d):
    # z normalized per coordinate. No exponential multiplier yet.
    t0=time.time()
    nz,Z=uniscale(z);nc,C=uniscale(c);zc=mul(nz,nc)
    M=[]
    T=outer(nz,nz)
    B=attach(T,times(volume(z,d-1),F(1,Z*Z)))
    print('base',len(B),len(B[0]),time.time()-t0,flush=True)
    addmat(M,B)
    Q=defaultdict(dict)
    P=m.mark(p)
    for a,x in P.items():Q[a[0]][a[1:]]=x
    for i,L in Q.items():
        v=mixed(z,d-1,L)
        h=defaultdict(int)
        for j,u in enumerate(zc):
            h[i,j]+=u;h[j,i]+=u
        addmat(M,attach(h,times(v,F(-1,Z*C))))
    print('mixed',len(M),len(M[0]),time.time()-t0,flush=True)
    from kernels import homogeneous,scaled
    A={(i,j,k+2):F(2*w,fact(k+2)*m.scale*m.scale) for (i,j,k),w in m.area(P,P,1,1).items()}
    P0,P1=scaled(homogeneous(A))
    X=defaultdict(int)
    for (i,j),w in P0.items():
        for k,y in enumerate(nc):X[i+k,j]+=w*y
    T=defaultdict(int)
    for (i,j),w in X.items():
        for k,y in enumerate(nc):T[i,j+k]+=w*y
    addmat(M,attach(T,[F(1,P1*C*C)]))
    print('angular',len(M),len(M[0]),time.time()-t0,flush=True)
    return M,duffy(outer(nz,nz)),Z*Z
def legendre(A):
    # Row j gives coefficients in x at y^j. Project in y.
    N=len(A)
    d=lcm(*(x.denominator for v in A for x in v))
    D=max(map(len,A))
    H=[[x.numerator*(d//x.denominator) for x in v] for v in A]
    W=fact(2*N)
    B=[]
    for j in range(N):
        v=[0]*D
        for i in range(j,N):
            p=W*fact(i)**2//(fact(i-j)*fact(i+j+1))
            for k,c in enumerate(H[i]):
                if c:v[k]+=p*c
        B.append(v)
    return B,d*W
def norms(M,Y,V,sg):
    t0=time.time()
    A,z=legendre(M);B,w=legendre(Y)
    print('Legendre',len(A),len(A[0]),z.bit_length(),time.time()-t0,flush=True)
    data='%d %d\n'%(len(A),len(A[0]))+''.join(str(2*i+1)+' '+' '.join(str(k) for k in r)+'\n' for i,r in enumerate(A))
    out=subprocess.check_output([os.environ['SQ1']],input=data.encode())
    v=[int(x) for x in out.split()]
    W,d=uniscale(ex(-sg))
    q=mul(W,v)
    L=lcm(*range(1,len(q)+2))
    r=F(sum(h*(L//(i+2)) for i,h in enumerate(q)),L*z*z*d)
    print('DHS^2',float(r),time.time()-t0,flush=True)
    h=[]
    for j,(u,v) in enumerate(zip(A,B)):
        h=plus(h,mul(u,v,2*j+1))
    L=lcm(*range(1,len(h)+2))
    a=F(sum(v*(L//(i+2)) for i,v in enumerate(h)),L*z*w*V)
    print('overlap',float(a),flush=True)
    return r,a
