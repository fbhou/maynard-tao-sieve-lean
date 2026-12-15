"""Exact polynomial integrals for section comparisons in dimensions six and above.
The k=l=2 contraction joins the two exterior coordinates in reverse order.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'five'))
from profiles import *
from math import prod
import subprocess, os, time
def tv(P,k=1):
    # multiply by (1-t)^k where t first
    out=defaultdict(int)
    for a,c in P.items():
        for j in range(k+1):
            out[(a[0]+j,)+a[1:]]+=(-1)**j*comb(k,j)*c
    return simple(out)
def indices(n,d,small=0):
    if not n:
        yield ()
        return
    for i in range(small,d//n+1):
        for h in indices(n-1,d-i,i):
            yield (i,)+h
def orderpoly(V,d,n):
    A=sorted((a[::-1] for a in indices(n,d)))
    assert len(V)==len(A)
    table=dict(zip(A,V))
    W={}
    from itertools import product
    for a in A:
        s=sum(a);c=0
        for e in product(*(range(i+1) for i in a)):
            c+=(-1)**(s-sum(e))*prod(comb(i,j) for i,j in zip(a,e))*table[ord0(e)]
        W[a[::-1]]=c*(F(d)//den(a+(d-s,)))
    return simple(W)
def orderpoly_fast(V,d,n):
    A=sorted((a[::-1] for a in indices(n,d)))
    assert len(V)==len(A)
    table=dict(zip(A,V))
    W={}
    G={}
    for a in sorted(A,key=sum):
        s=sum(a);t=[0]*s
        for j,y in enumerate(a):
            if y:
                b=ord0(a[:j]+(y-1,)+a[j+1:])
                for i,z in enumerate(G[b]):t[i]+=y*z
        assert all(z%(s-i)==0 for i,z in enumerate(t))
        t=[z//(s-i) for i,z in enumerate(t)]+[table[a]]
        c=sum((-1)**(s-i)*z for i,z in enumerate(t))
        G[a]=t
        W[a[::-1]]=c*(F(d)//den(a+(d-s,)))
    return simple(W)
def mark(P,k=0):
    # separate a symmetric axis to join k exterior variables
    g={}
    for a,c in P.items():
        for j in range(k,len(a)):
            if j>k and a[j]==a[j-1]:continue
            g[a[:k]+(a[j],)+a[k:j]+a[j+1:]]=c
    return g
def mult_l(P,k=1):
    # multiply by 1-sum(Y), all axes from k on are symmetric.
    g=defaultdict(int)
    for a,c in P.items():
        g[a]+=c
        for j in range(k):
            g[a[:j]+(a[j]+1,)+a[j+1:]]-=c
        for j in range(k,len(a)):
            if j+1<len(a) and a[j+1]==a[j]:continue
            z=a[j]+1
            b=a[:j]+(z,)+a[j+1:]
            g[b]-=c*(1+a[j+1:].count(z))
    return simple(g)
def integral_step(P):
    # one exterior variable will be added
    D=max(map(max,P))
    C=lcm(*range(1,D+3))
    h=[defaultdict(int) for _ in range(D+3)]
    for a,c in mark(P).items():
        u=a[0]
        for i,w in [(0,C//((u+1)*(u+2))),(1,C//(u+1))]:
            b=tuple(sorted((i,)+a[1:]))
            h[u+2-i][(0,)+b]+=b.count(i)*c*w
    w={}
    for b in reversed(h):
        w=mult_l(w);add(w,1,b)
    return simple(w),C
def area(P,Qp,ik=0,jk=0):
    d=len(next(iter(P)))-ik
    assert len(next(iter(Qp)))-jk==d
    if d>=9 or max(len(P),len(Qp))>=1000000:
        from reduced import paired
        return dict(paired(P,Qp,ik,jk))
    t0=time.time()
    def contents(A):
        return str(len(A))+'\n'+''.join(' '.join(map(str,a))+' '+str(c)+'\n' for a,c in A.items())
    data=f'{d} {ik} {jk}\n'+contents(P)+contents(Qp)
    exe=Path(os.environ['PAIR_EXE']).resolve()
    out=subprocess.check_output([str(exe)],input=data.encode()).decode()
    g={}
    for line in out.splitlines():
        a,b,c=map(int,line.split())
        z=(b,)
        for i in range(2 if ik+jk==4 else ik+jk):
            a,k=divmod(a,100)
            z=(k,)+z
        assert a==0 and z not in g
        g[z]=c
    print('factorials',d,ik,jk,len(P),len(Qp),len(g),round(time.time()-t0,2),flush=True)
    return g
def symprodA(p):
    # ∫_{|Y|≤R} (R+t-|Y|)(R+s-|Y|) p²
    t=defaultdict(Q)
    for (d,),w in area(p,p).items():
        t[0,0,d+2]+=Q(2*w,F(d+2))
        t[1,0,d+1]+=Q(w,F(d+1));t[0,1,d+1]+=Q(w,F(d+1))
        t[1,1,d]+=Q(w,F(d))
    return t
def kernel(p,n,B,z):
    a=symprodA(p)
    # C ∫(R+t-|Y|)p(Y)(R-|Z|)p(s,Z)
    for (i,j,d),w in area(mark(p),mark(p),1,1).items():
        w*=n-1
        # R-|Z|=(R-|Y|)+u
        a[j,0,d+i+3]+=Q(w*F(i)*(i+3),F(d+i+3))
        a[j,1,d+i+2]+=Q(w*F(i)*(i+2),F(d+i+2))
    for (i,u,j,d),w in area(mark(p),mark(B,1),1,2).items():
        # U_s(t,Z)B_t(s,Z)
        a[j,i+u,d+1]-=Q((n-1)*w,z*F(d+1))
    return simple(a)
def diag(p,n,M):
    # B=(m-L)U−ΣK_i U
    P=extend(p);U=mult_l(P)
    p2,d=integral_step(p)
    z=d*M.denominator
    B={}
    add(B,M.numerator*d, U)
    add(B,-z,mult_l(U));add(B,-M.denominator,p2)
    B=simple(B)
    del p2,P
    Z=B.copy(); add(Z,-M.numerator*d,U); add(Z,M.numerator*d,tv(U))
    del U
    Z=simple(Z)
    iz0={(0,)+a[1:]:c for a,c in Z.items() if a[0]==0}
    add(Z,-1,tv(iz0,n-1))
    Z=simple(Z)
    Z={(a[0]-1,)+a[1:]:c for a,c in Z.items()}
    assert min(a[0] for a in Z)>=0
    g=[defaultdict(Q) for i in range(3)]
    for (k,),w in area(p,p).items():
        g[0][0,k+2]+=Q(2*w,F(k+2))
    # ∫Z(t)^2 * t² and ∫U(t) Z(t) t
    for (i,j,k),w in area(Z,Z,1,1).items():
        g[1][i+j,k]+=Q(w,z*z*F(k))
    for (i,k),w in area(Z,p,1,0).items():
        g[2][i,k+1]+=Q(w,z*F(k+1))
    return g,B,z,{(a[0]+1,)+a[1:]:c for a,c in Z.items()},iz0

def gramall(p,n,l):
    out={}
    same=area(p,p);other=area(mark(p),mark(p),1,1)
    for i in range(l+1):
        for j in range(i+1):
            f=defaultdict(int)
            for (d,),c in same.items():f[d+1+i+j]+=n*c*F(i+j)
            for (u,v,d),c in other.items():
                f[d+2+i+j+u+v]+=n*(n-1)*c*F(i+v)*F(j+u)
            out[i,j]=[{k+b:Q(w*prod(range(k,k+b)),F(k+b)) for k,w in f.items()} for b in range(3)]
    return out


scale=10**16
def cross(p,n,l,Z,z):
    ZZ={(a,b,k): Q(w*(n-1),z*z*F(k)) for (a,b,k),w in area(mark(Z,1),mark(Z,1),2,2).items()}
    ZV=defaultdict(Q); ZH=[defaultdict(Q) for _ in range(l+1)]
    for (i,d),w in area(Z,p,1,0).items():
        ZV[i,0,d+1]+=Q(w,z*F(d+1))
        ZV[i+1,0,d]+=Q(w,z*F(d))
        for j in range(l+1):ZH[j][i+j,d+1]+=Q(w,z*F(d+1))
    for (i,a,j,d),w in area(mark(Z,1),mark(p),2,1).items():
        w*=n-1
        ZV[i+j,0,d+a+2]+=Q(w*F(a)*(a+2),z*F(d+a+2))
        for u in range(l+1):ZH[u][i+j,d+a+u+2]+=Q(w*F(a+u),z*F(d+a+u+2))
    return ZZ,ZV,ZH

def all_tables(p,n,M,l=4,progress=lambda name,x:None):
    t=time.time()
    g,B,z,Z,b0=diag(p,n,M)
    print('sections',time.time()-t,flush=True)
    progress('sections',(g,B,z,Z,b0))
    K=kernel(p,n,B,z)
    print('kernel',time.time()-t,flush=True)
    progress('kernel',K)
    G=gramall(p,n,l)
    print('gram',time.time()-t,flush=True)
    progress('gram',G)
    A=cross(p,n,l,Z,z)
    print('cross',time.time()-t,flush=True)
    progress('cross',A)
    Z0={a[1:]:c for a,c in b0.items()}
    R=defaultdict(Q)
    for (i,j,k),w in area(mark(Z0),mark(Z0),1,1).items():
        R[i+j,k]+=Q(w,z*z*F(k))
    y=defaultdict(Q)
    for (i,j,k),w in area(mark(p),mark(p),1,1).items():y[i+j,k+2]+=Q(2*w,F(k+2))
    d1={tuple([a[0]-1]+list(a[1:])):a[0]*c for a,c in mark(mult_l(p,0)).items() if a[0]}
    deriv=defaultdict(Q)
    for (i,j,k),w in area(d1,d1,1,1).items():deriv[i+j,k]+=Q(w,F(k))
    out=dict(D=g,K=K,G=G,M=M,n=n,l=l,A=A,R=R,Y=y,deriv=deriv)
    print('axes',time.time()-t,flush=True)
    progress('all',out)
    return out

def normalize(s):
    ZZ,ZV,ZH=s['A']
    for x in s['D']+[s['K'],s['R'],s['Y'],s['deriv'],ZZ,ZV]+ZH+[b for v in s['G'].values() for b in v]:
        for i in x:x[i]/=scale**2
    return s

def compile_helpers(folder,width=8):
    path=Path(folder).resolve()
    path.mkdir(parents=True,exist_ok=True)
    for name,src in [('pair',here/'contraction.cpp'),('square',here.parent/'five'/'square.cpp')]:
        target=path/('fast_'+name+('.exe' if os.name=='nt' else ''))
        opt=[] if width==8 else ['-DCONTRACTION_DIM='+str(width)]
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',*opt,
            str(src),'-lgmpxx','-lgmp','-o',str(target)],check=True)
        os.environ[name.upper()+'_EXE']=str(target)

def height(V,n,d,degree):
    # exact degree elevation on a symmetric coefficient array
    idx=sorted(a[::-1] for a in indices(n,d))
    assert len(V)==len(idx)
    h=dict(zip(idx,V));s=scale
    for t in range(d+1,degree+1):
        u={}
        for k in indices(n,t):
            a=k[::-1]
            v=(t-sum(a))*h.get(a,0)
            for j,x in enumerate(a):
                if x:v+=x*h[ord0(a[:j]+(x-1,)+a[j+1:])]
            u[a]=v
        s*=t;h=u
    return Q(max(abs(c) for c in h.values()),s)

