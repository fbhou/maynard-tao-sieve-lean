"""Computations of the mixed kernel with all local cross terms retained."""
from energy7 import *
from kernels import homogeneous,outer,trans,triangle,scaled,sx,action,integral
from profiles import simple,add

def kernels(s):
    n=6
    K=homogeneous(s['K'])
    ZZ,ZV,ZH=s['A']
    z=homogeneous(ZZ)
    assert trans(z)==z and all(i>0 and j>0 for i,j in z)
    t=homogeneous(ZV)
    assert all(i>0 for i,j in t)
    add(K,C,z)
    add(K,-C,t)
    add(K,-C,trans(t))
    K=simple(K)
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
    add(hi,C/n,W)
    for j,v in enumerate(G):
        h=radial(ZH[j])
        assert h[0]==0 and v[0]==0
        a=outer(h,v)
        add(hi,C,a);add(hi,C,trans(a))
    add(hi,-1,outer(k,w));add(hi,-1,outer(w,k));add(hi,k[0],outer(w,w))
    lo=hi.copy();add(lo,1,K)
    lo=simple(lo);hi=simple(hi)
    assert all(j>0 for i,j in lo)
    return K,hi,lo,probe

def hs(hi,lo,J):
    # J majorizes reciprocal of the radial polynomial.
    # Truncate Taylor on [0,1/2] with an upper tail coefficient.
    d=32
    p=[comb(j+6,6) for j in range(d)]
    p+=[(128-value(p,F(1,2)))*(2**d)]
    q=[1]*16+[2]
    A=mul(J,p)
    B=mul(r2t(J),q)
    l0,d0=scaled(lo)
    l1,d1=scaled(hi)
    lx=sx(l1)
    pieces=[]
    for P,h,X,Y,i,j in [(l0,d0,A,A,1,1),(sx(l0),d0,B,A,7,1),
       (trans(lx),d1,A,B,1,7),(sx(trans(lx)),d1,B,B,7,7)]:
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
    assert p[:4]==[0]*4
    y=r2t(p[4:])
    n=integral(mul([0,1],power([1,-1],7),E,v,v))
    a=integral(mul(f,v))/n
    b=integral(mul([0,1],[1,-1],y,y,inv))/n
    print('rayleigh, action, off',float(a),float(b),float(b-a*a),flush=True)
    h=hs(hi,lo,inv)
    print('HS bound',float(h),flush=True)
    assert n>0 and F(94,100)<=a<=F(95,100)
    assert b-a*a<=F(1,10000) and h<=F(15,10)

