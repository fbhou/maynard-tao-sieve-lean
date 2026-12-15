"""Exact two-variable kernels. All stored coefficients are rational."""
from scalar import *
from profiles import simple,add
from collections import defaultdict
import subprocess,os
def homogeneous(P):
    # Horner substitution R=1-s-t
    d=max(k for i,j,k in P)
    den=lcm(*(v.denominator for v in P.values()))
    h=[{} for k in range(d+1)]
    for (i,j,k),x in P.items():
        h[k][i,j]=int(x*den)
    z={}
    for row in reversed(h):
        Z=defaultdict(int)
        for (i,j),x in z.items():
            Z[i,j]+=x;Z[i+1,j]-=x;Z[i,j+1]-=x
        add(Z,1,row);z=simple(Z)
    return {a:F(c,den) for a,c in z.items()}
def outer(x,y):
    return {(i,j):v*u for i,v in enumerate(x) if v for j,u in enumerate(y) if u}
def trans(P):return {(j,i):c for (i,j),c in P.items()}
def kernels(s):
    n=4
    K=homogeneous(s['K'])
    assert trans(K)==K
    w,G,probe=functions()
    l=len(G)
    # d=(1,-s,0,0,...), c=(w,0,g_0,g_1,...)
    aa=[w,[]]+G;bb=[[1],[0,-1]]+[[]]*l
    # W0=L S0+S1, S0, H(x^i)=L S_i
    terms=[[(0,1),(1,0)],[(0,0)]]+[[(i,1)] for i in range(l)]
    def gram(i,j):
        Z={}
        for u,a in terms[i]:
            for v,b in terms[j]:
                tag=max(u,v),min(u,v)
                for c in range(a+b+1):
                    add(Z,(-1)**c*comb(a+b,c),s['G'][tag][c])
        return r2t([Z.get(k,0) for k in range(max(Z)+1)])
    W={}
    for i,a in enumerate(aa):
        for j,b in enumerate(aa):
            P=gram(i,j) # Gram at radius 1-s
            add(W,1,outer(mul(bb[i],P),bb[j]))
            add(W,-1,outer(mul(bb[i],P),b))
            add(W,-1,outer(a,mul(bb[j],P)))
            add(W,P[0],outer(a,b))
    W=simple(W)
    assert all(j>0 for i,j in W)
    # s>=t. K is used only when s+t<=1.
    k=[K.get((i,0),0) for i in range(max(i for i,j in K)+1)]
    hi={}
    add(hi,F(6,5)*F(101,100)/(n*g),W)
    add(hi,-1,outer(k,w));add(hi,-1,outer(w,k));add(hi,k[0],outer(w,w))
    lo=hi.copy();add(lo,1,K)
    lo=simple(lo);hi=simple(hi)
    assert all(j>0 for i,j in lo)
    return K,hi,lo,probe

def action(K,hi,probe):
    # integrate hi(s,t) on t<s and hi(t,s) on t>s;
    # add K on 0<t<1-s. No intersection splitting needed.
    L=max(len(probe)+max(i+j for i,j in p)+2 for p in (K,hi))
    M=[0]*L
    extra=defaultdict(F)
    for (i,j),x in hi.items():
        for k,c in enumerate(probe):
            M[i+j+k+1]+=x*c*(F(1,j+k+1)-F(1,i+k+1))
            M[j]+=x*c*F(1,i+k+1)
    for (i,j),x in K.items():
        for k,c in enumerate(probe):
            extra[i,j+k+1]+=x*c*F(1,j+k+1)
    for (i,j),x in extra.items():
        if x:
            for k in range(j+1):
                M[i+k]+=x*((-1)**k*comb(j,k))
    while M and not M[-1]:M.pop()
    return M
def scaled(P):
    d=lcm(*(x.denominator for x in P.values()))
    return {a:int(v*d) for a,v in P.items() if v},d
def sx(P):
    # substitution s=1-x
    z=defaultdict(int)
    for (i,j),v in P.items():
        for k in range(i+1):z[k,j]+=v*((-1)**k*comb(i,k))
    return simple(z)
def square(P):
    exe=Path(os.environ['SQUARE_EXE']).resolve()
    inp=str(len(P))+'\n'+''.join(f'{i} {j} {v}\n' for (i,j),v in P.items())
    txt=subprocess.check_output([str(exe)],input=inp.encode()).decode()
    a=[tuple(map(int,s.split())) for s in txt.splitlines()]
    return {(i,j):v for i,j,v in a}
def triangle(B,h,A,Z,p,q):
    # exact integral for 0<y<x<1/2 of B^2 A(x) Z(y) / (x^p y^q h^2)
    D=square(B)
    a,u=uniscale(A);b,v=uniscale(Z)
    L=max(i+j for i,j in D)+len(a)+len(b)+3
    S=lcm(*range(1,L+1))
    # integrate y first then x, and collect diagonals.
    ans=[0]*(L+1)
    T={}
    for (i,j),c in D.items():
        assert j>=q and i+j>=p+q-1
        if j not in T:
            T[j]=[w*(S//(j+k-q+1)) for k,w in enumerate(b)]
        z=T[j]
        for k,w in enumerate(z):
            ans[i+j+k+1-q]+=w*c
    out=0
    for k,y in enumerate(ans):
        if not y:continue
        assert k>=p
        for i,x in enumerate(a):
            t=k+i-p+1
            assert 1<=t<=L
            out+=y*x*(S//t)*(1<<(L-t))
    return F(out,(S**2)*h**2*u*v*(1<<L))
def integral(X):
    return sum(F(c,i+1) for i,c in enumerate(X))
def hs(hi,lo,J):
    # J majorizes reciprocal of the radial polynomial.
    # Truncate Taylor on [0,1/2] with an upper tail coefficient.
    d=24
    p=[comb(j+4,4) for j in range(d)]
    p+=[(32-value(p,F(1,2)))*(2**d)]
    q=[1]*16+[2]
    A=mul(J,p)
    B=mul(r2t(J),q)
    l0,d0=scaled(lo)
    l1,d1=scaled(hi)
    lx=sx(l1)
    pieces=[]
    for P,h,X,Y,i,j in [(l0,d0,A,A,1,1),(sx(l0),d0,B,A,5,1),
       (trans(lx),d1,A,B,1,5),(sx(trans(lx)),d1,B,B,5,5)]:
        z=triangle(P,h,X,Y,i,j)
        print('HS piece',float(z),flush=True)
        pieces.append(z)
    return 2*sum(pieces)
def check(s,E,inv):
    assert positive(subtract(mul(E,inv),[1]),'inverse')>=0
    K,hi,lo,v=kernels(s)
    print('K,hi,lo terms',len(K),len(hi),len(lo),flush=True)
    f=action(K,hi,v)
    assert f[0]==0
    p=r2t(f[1:])
    assert p[:3]==[0]*3
    y=r2t(p[3:])
    n=integral(mul([0,1],power([1,-1],5),E,v,v))
    a=integral(mul(f,v))/n
    b=integral(mul([0,1],[1,-1],y,y,inv))/n
    print('rayleigh, action, off',float(a),float(b),float(b-a*a),flush=True)
    h=hs(hi,lo,inv)
    print('HS bound',float(h),flush=True)
    assert n>0 and F(83,100)<=a<=F(88,100)
    assert b-a*a<=F(1,250) and h<=F(6,5)
