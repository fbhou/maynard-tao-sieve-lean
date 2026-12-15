"""Additional integral routines for the reduced kernel certificate."""
import factorial as m
from fractions import Fraction as Q
from collections import defaultdict
from pathlib import Path
from math import factorial as F, prod
import subprocess,os,time,tempfile

class Stream:
    """Mark one symmetric position without materializing all its orbits."""
    def __init__(self,p,k):
        self.p=p;self.k=k
    def items(self):
        k=self.k
        for a,c in self.p.items():
            for j in range(k,len(a)):
                if j>k and a[j]==a[j-1]:continue
                yield a[:k]+(a[j],)+a[k:j]+a[j+1:],c
    def __len__(self):
        k=self.k
        return sum(1+sum(a[j]!=a[j-1] for j in range(k+1,len(a))) for a in self.p)
    def __iter__(self):
        return (a for a,c in self.items())
def tag(p,k=0):
    return Stream(p,k) if len(p)>=1000000 else m.mark(p,k)
def paired(P,Qp,ik,jk):
    # Same contraction as factorial.area, one entry at a time.
    # The ith polynomial is symmetric in the axes after its prefix.
    d=len(next(iter(P)))-ik
    assert len(next(iter(Qp)))-jk==d
    t0=time.time()
    exe=Path(os.environ['PAIR_EXE']).resolve()
    with tempfile.TemporaryFile(dir=exe.parent) as src,tempfile.TemporaryFile(dir=exe.parent) as raw:
        src.write(f'{d} {ik} {jk}\n'.encode())
        for A in (P,Qp):
            src.write(f'{len(A)}\n'.encode())
            for a,c in A.items():src.write((' '.join(map(str,a))+' '+str(c)+'\n').encode())
        src.seek(0)
        subprocess.run([str(exe)],stdin=src,stdout=raw,check=True)
        raw.seek(0)
        count=0
        for line in raw:
            a,b,c=map(int,line.split())
            z=(b,)
            for i in range(2 if ik+jk==4 else ik+jk):
                a,k=divmod(a,100);z=(k,)+z
            assert a==0
            count+=1
            yield z,c
        print('factorials',d,ik,jk,len(P),len(Qp),count,round(time.time()-t0,2),flush=True)

def kernel_cross(p,n,M,l,Z,z,b0,lowZ,lowz):
    # Use B_t=Ztilde_t+m t Uhat_t+(1-t)^(n-1) B_*.
    # The three-exterior-power contraction is shared by K, ZV and ZH.
    K=m.symprodA(p)
    for (i,j,d),w in paired(tag(p),tag(p),1,1):
        w*=n-1
        K[j,0,d+i+3]+=Q(w*F(i)*(i+3),F(d+i+3))
        K[j,1,d+i+2]+=Q(w*F(i)*(i+2),F(d+i+2))
        K[j,i+1,d+2]-=Q(2*w,F(d+2))*M
    R={a[1:]:c for a,c in b0.items()}
    for (i,j,d),w in paired(tag(p),tag(R),1,1):
        for k in range(n):
            K[j,i+k,d+1]-=Q((n-1)*w*(-1)**k*m.comb(n-1,k),z*F(d+1))
    ZZ={(a,b,k):Q(w*(n-1),lowz*lowz*F(k)) for (a,b,k),w in paired(tag(lowZ,1),tag(lowZ,1),2,2)}
    ZV=defaultdict(Q); ZH=[defaultdict(Q) for _ in range(l+1)]
    for (i,d),w in paired(Z,p,1,0):
        ZV[i,0,d+1]+=Q(w,z*F(d+1))
        ZV[i+1,0,d]+=Q(w,z*F(d))
        for j in range(l+1):ZH[j][i+j,d+1]+=Q(w,z*F(d+1))
    for (i,a,j,d),w in paired(tag(Z,1),tag(p),2,1):
        w*=n-1
        K[a,i+j,d+1]-=Q(w,z*F(d+1))
        ZV[i+j,0,d+a+2]+=Q(w*F(a)*(a+2),z*F(d+a+2))
        for u in range(l+1):ZH[u][i+j,d+a+u+2]+=Q(w*F(a+u),z*F(d+a+u+2))
    return m.simple(K),(ZZ,ZV,ZH)

def checked_tables(p,n,M,lowp,lowM,eta,l=4):
    # Keep the high profile for the diagonal, the interaction and both
    # residual/Gram cross terms. Only the off-diagonal residual pair uses lowp.
    from one import radial,r2t,positive,subtract,times
    from math import factorial as fac
    g,B,z,Z,b0=m.diag(p,n,M)
    del B
    _,_,lowz,lowZ,_=m.diag(lowp,n,lowM)
    A={(a[0]-1,)+a[1:]:v*lowz for a,v in Z.items()}
    for a,v in lowZ.items():
        b=(a[0]-1,)+a[1:]
        A[b]=A.get(b,0)-v*z
    denom=z*lowz
    gap=defaultdict(Q)
    for (i,j,k),v in paired(A,A,1,1):
        gap[i+j,k]+=Q(v,denom*denom*fac(k))
    del A
    a=r2t(radial(gap))
    assert not any(a[:n+1])
    positive(subtract(times(radial(g[0],n+1),eta**2),[0]+r2t(a[n+1:])),'profile substitution')
    print('PASS: replacement with residual factor',float(eta),flush=True)
    K,terms=kernel_cross(p,n,M,l,Z,z,b0,lowZ,lowz)
    del Z,lowZ
    G=m.gramall(p,n,l)
    mark,area,mult_l=m.mark,m.area,m.mult_l
    Z0={a[1:]:c for a,c in b0.items()}
    R=defaultdict(Q)
    for (i,j,k),w in area(mark(Z0),mark(Z0),1,1).items():
        R[i+j,k]+=Q(w,z*z*F(k))
    y=defaultdict(Q)
    for (i,j,k),w in area(mark(p),mark(p),1,1).items():y[i+j,k+2]+=Q(2*w,F(k+2))
    d1={tuple([a[0]-1]+list(a[1:])):a[0]*c for a,c in mark(mult_l(p,0)).items() if a[0]}
    deriv=defaultdict(Q)
    for (i,j,k),w in area(d1,d1,1,1).items():deriv[i+j,k]+=Q(w,F(k))

    out=dict(D=g,K=K,G=G,M=M,n=n,l=l,A=terms,R=R,Y=y,deriv=deriv)
    return m.normalize(out)

