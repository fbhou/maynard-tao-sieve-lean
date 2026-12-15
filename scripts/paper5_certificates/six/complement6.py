import moments as source
from one import *
from profiles import tab,ordpoly
g=F(87,1000)
from functools import lru_cache
from itertools import permutations
psi=[F(a,10**7) for a in [10000000,-72429162,408574826,-1471303690,3085624783,-3665317693,2284199404,-579434935]]
sg,q,r,A,B,C=[F(a,10**6) for a in (1033003,663482,506449,925509,756825,741825)]
T=F(89,100)
v=[A,3*B,-3*C]
N=F(9363,100000)
def volume(z):
    a=mul(z,z)
    coeff=power([y*fact(i) for i,y in enumerate(a)],4)
    return [c/fact(k+4) for k,c in enumerate(coeff)]
def mixed(z):
    b,L=uniscale(z)
    @lru_cache(maxsize=None)
    def seq(i):return [c*fact(k+i) for k,c in enumerate(b)]
    @lru_cache(maxsize=None)
    def pair(i,j):return mul(seq(i),seq(j))
    P=source.trial()
    B=[]
    for a in tab(26,4):
        i,j,k,u=a
        c=P[a]*len(set(permutations(a)))
        B=plus(B,[0]*sum(a)+mul(pair(i,j),pair(k,u),c))
    return [F(x,source.scale*L**4*fact(5+i)) for i,x in enumerate(B)]
def fiber():
    # Orthogonalize 1,x,... against x dx on [0,1].
    def dot(x,y):
        return sum(F(c,i+2) for i,c in enumerate(mul(x,y)))
    m=F(9994,10000)
    d=[1+T*(q-r),T*r]
    P=[]
    den=[1];num=[0]
    for j in range(7):
        a=[0]*j+[1]
        for h in P:
            a=subtract(a,times(h,dot(a,h)/dot(h,h)))
        P.append(a)
        v=[0]+[-psi[k]*dot([0]*(k-1)+[1],a) for k in range(1,8)]
        e=mul(dot(a,a),plus(d,[F((-1)**j,j+1)]))
        num=plus(mul(num,e),mul(v,v,den))
        den=mul(den,e)
    positive(subtract(mul(den,subtract([1],mul(m,ex(-sg,20)))),num),'fiber')
    elems=[([1,-q,r],[A,B]),([1,-q],[A,B,-C])]
    for a,b in elems:positive(subtract(mul(ex(sg),a),b),'exponential weight')
    w=[0,-3*B/A,3*C/A]
    z=mul(1/A,cm(*(power(w,k) for k in range(25))))
    W=ex(sg,20)
    W[-1]+=F(1,fact(19))
    top=sum(W)
    total=sum(x/(i+1) for i,x in enumerate(mul(W,psi,psi,z)))
    print('fiber integral ratio',float(3*top*total/(m*T)))
    assert 0<C<B and 0<r<q<1 and 0<sg<F(11,10) and 0<A<1 and m*T>3*top*total
def projection(U):
    w=[0,-3*B/A,3*C/A]
    w=subtract([1],mul(v,F(3,4)))
    z=mul(psi,cm(*(power(w,k) for k in range(19))),F(3,4))
    for m in [-1,1]:
        positive(plus(mul(v,F(1,10**7)),times(subtract(mul(v,z),psi),m)),'psi/V')
    s=mul(z,z,ex(sg))
    norm=sum(x/(k+1) for k,x in enumerate(s))
    print('lower approximation for N',float(norm),flush=True)
    assert F(93635,10**6)<norm<F(94,1000)
    a=r2t(volume(z))
    b=r2t(mixed(z))
    p=[F(159,10**4),F(47,1000),-F(26,1000)]
    err=F(1,10**4)
    left=mul(power([1,-1],4),subtract(mul(a,U),mul(b,b)))
    right=mul(subtract(p,[err]),U,ex(sg),N**4)
    positive(subtract(right,left),'angle')
    for j in [1,5]:
        # Z=X^2/j
        w0=[A,B,-C/j]
        w1=[5*p[0],p[1],p[2]/j]
        y=cm([F(1007144,10**6)-g], [0,-T*q,T*r*(1-F(1,j))],mul(w1,-T*A/3))
        positive(subtract(mul(ex(sg),y),mul(w0,T)),'coercive')
    print('pass: projection, coercivity g',float(g),flush=True)
