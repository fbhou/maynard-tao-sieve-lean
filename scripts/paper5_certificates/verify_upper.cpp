// Verification of the two-variable piecewise bilinear price.
// Usage: verify_upper 360 220 257650 TABLE.bin
// Read a proposed table of native doubles and round to integers at scale H0.
// Only integer or rational computations enter the proof after that choice.
// For supported meshes all size bounds fit signed 64 bits except the
// products explicitly formed with W and the GMP computations.
#include <gmpxx.h>
#include <cstdlib>
#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <vector>
#include <map>
#include <string>
#include <cmath>
using namespace std;
using I=int64_t;
using W=__int128_t;
using Z=mpz_class;
using R=mpq_class;
constexpr I H0=25000000,U=4*H0,Q=I(1)<<34,V=I(1)<<30;
static void require(bool ok){if(!ok){fputs("check failed\n",stderr);exit(2);}}
static I fl(I a,I b){require(b>0);I x=a/b;return x-(x*b>a);}
static I ce(I a,I b){return -fl(-a,b);}
static I num(const Z &x){return stoll(x.get_str());}
static I lower(R x,I s){
    Z a,b;
    x.canonicalize();
    a=x.get_num()*Z(to_string(s));b=x.get_den();
    mpz_fdiv_q(a.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return num(a);
}
static I upper(const R&x,I s){return -lower(-x,s);}
static R rat(int a,int b=1){ R r(a,b);r.canonicalize();return r; }
static R rootLo(int a,int b,int k,const Z &K){
    // floor root of a/b scaled by K
    Z v=a;
    for(int i=0;i<k;i++)v*=K;
    v/=b;
    mpz_root(v.get_mpz_t(),v.get_mpz_t(),k);
    R r(v,K);r.canonicalize();return r;
}
struct Kernel {
   int k,l;
   I w0,w1,pos,neg;
   inline I value(int h)const{
       I a=h;
       // ceil(a*pos/V) for nonnegative h, floor(a*neg/V) otherwise
       I den=U+(a>=0? (a*pos+V-1)/V : -((-a*neg+V-1)/V));
       require(den>U/100);
       return fl(a*(a>=0?w0:w1),den);
   }
};
struct Partial {
    R low=3,high=0,w=0,wt=0,err=0;
    void slab(int n,int m,int k,int l,int i,int j,const R&A,const R&B,const R&tiny){
        // t^2 in [k/n,(k+1)/n], t^3 in [l/m,(l+1)/m]
        // child at offsets (i,j)
        R x=A+tiny,y=B;
        if(y+tiny<A)return;
        low=min(low,A);high=max(high,R(B+tiny));
        err+=4*tiny;
        if(x>=y)return;
        R p0=(i==k?k+1:-k),p2=(i==k?-n:n);
        R d0=(j==l?l+1:-l),d3=(j==l?-m:m);
        R a=x,b=y;
        for(int z=0;z<=6;z++){
            R v=2*(b-a)/(z+1);
            if(z==0)w+=p0*d0*v;
            if(z==2)w+=p2*d0*v;
            if(z==3)w+=p0*d3*v;
            if(z==5)w+=p2*d3*v;
            if(z==1)wt+=p0*d0*v;
            if(z==3)wt+=p2*d0*v;
            if(z==4)wt+=p0*d3*v;
            if(z==6)wt+=p2*d3*v;
            a*=x;b*=y;
        }
    }
    void append(int i,int j,int m,vector<Kernel>&group)const{
        if(!w&&!err)return;
        require(w>=0&&low<=high&&high<rat(9,4));
        R e=max(rat(5,4),rat(5*min(8*m,j),6*m));
        require(e>high);
        R t=high;
        if(w>0)t=min(high,R((wt+3*err)/w));
        require(t>=low);
        R g=t+(high-t)*(t-low)/(e-high-low+t);
        require(g<=high&&g>=t);
        Kernel o={i,j,lower(w,Q),upper(w+err,Q),upper(t,V),upper(g,V)};
        require(o.w0>=0&&o.w1<=Q/3&&o.pos<=o.neg&&o.neg<=3*V);
        group.push_back(o);
    }
};
static vector<Kernel> weights(int n,int m,int i,bool half){
   // integrate 2*Lambda(nt^2-i)*Lambda(mt^3-j) over t^2<=i/n for half, over t>=0 otherwise
   Z K=Z(1)<<82;R tiny=R(1,K);
   map<int,Partial> pieces;
   for(int k=max(0,i-1);k<=i;k++){
       if(k==i&&half)continue;
       R a=rootLo(k,n,2,K),b=rootLo(k+1,n,2,K);
       int L=int(lower(a*a*a,m));
       R up=b+tiny;
       int L1=int(lower(up*up*up,m));
       for(int l=L;l<=L1;l++){
           R c=rootLo(l,m,3,K),d=rootLo(l+1,m,3,K);
           for(int j=l;j<=l+1;j++)pieces[j].slab(n,m,k,l,i,j,max(a,c),min(b,d),tiny);
       }
   }
   vector<Kernel> out;
   for(auto &[j,v]:pieces)v.append(i,j,m,out);
   return out;
}
static I logUpper(int i,int n){
   // log(i/n) = 2 sum atanh with range reduced to [1,2], signed powers of two
   int sign=0;
   while(i<n){i*=2;sign--;}
   while(i>2*n){n*=2;sign++;}
   auto approx=[](int i,int n){
       R z=rat(i-n,i+n),v=0,y=z;
       for(int k=1;k<=41;k+=2){v+=y/k;y*=z*z;}
       return R(2*v);
   };
   R a=approx(i,n),b=approx(2,1);
   // tail <= 3*(1/3)^43 < 10^(-18)
   return upper(a+sign*b+rat(1,1000000000),Q);
}
static I bound(int n,int i,I amount){
    I q=-ce(Q*amount,1000000);
    if(!i)return q+fl(35*Q,100)-logUpper(1,n);
    return q+fl(I(i-n)*Q,n)-logUpper(i,n)
          -(i<=2?ce(8*Q,100):ce(Q,8*I(i-1)*(i-1)));
}
static int tail(int i,int n){
   if(!i)return H0/20;
   if(i<=3*n)return -11*H0/160;
   return 0;
}
int main(int argc,char**argv){
   if(argc!=5){fputs("Usage: verify_upper N M amount TABLE.bin\n",stderr);return 2;}
   int n=atoi(argv[1]),m=atoi(argv[2]),amount=atoi(argv[3]);
   require(100<=n&&n<=1500&&m>=20&&m<=n&&amount>0&&amount<=265000);
   int S=5*n,P=8*m;
   vector<vector<Kernel>> K(S+1),D(S+1);
   for(int k=0;k<=S;k++){
       if(k<S)K[k]=weights(n,m,k,false);
       if(k)D[k]=weights(n,m,k,true);
   }
   using row=vector<int>;
   vector<row> H(S+1,row(P+1)),B=H,C=H;
   FILE *f=fopen(argv[4],"rb");require(f!=nullptr);
   for(int i=0;i<=S;i++){
      for(int j=0;j<=P;j++){
          double x=0;require(fread(&x,sizeof(x),1,f)==1);
          require(isfinite(x)&&fabs(x)<=11);
          I h=llround(x*H0);
          require(h>=-10*H0&&h<=10*H0);
          H[i][j]=int(h);
      }
      require(H[i][P]==tail(i,n));
   }
   require(fgetc(f)==EOF);fclose(f);
   printf("table %d by %d, step (1/%d,1/%d), target -%d/1000000\n",S+1,P+1,n,m,amount);
   for(int i=0;i<=S;i++)for(int j=0;j<=P;j++){
      I h=H[i][j],u=min(j+1,P);
      if(i==S)require(!h);
      if(i==0||(i>=4*n&&j<=2*m))require(h>=0);
      if(h<0){
          require(-25*h*u<=14*H0*m);
          require(W(-h)*(-h)*(-h)*u*512<=W(H0)*H0*H0*m*343);
      }
      I pen=j==0?0:max<I>(0,H[i][j-1]+H[i][min(P,j+1)]-2*h);
      I b=2*h-pen;
      if(i==0&&j)b=min<I>(b,B[0][j-1]);
      if(i==1)b=min<I>(b,B[0][j]);
      if(i==0)require(b>=0);
      require(b>=-20*H0&&b<=20*H0);
      B[i][j]=int(b);
   }
   for(int i=0;i<=S;i++)for(int j=0;j<=P;j++){
      I b=B[i][j];
      I c=2*b;
      if(i>0&&i<S)c-=max<I>(0,B[i-1][j]+B[i+1][j]-2*b);
      require(c<=10*U&&5*c>=-4*U&&5*c*j>=-6*U*m);
      C[i][j]=int(c);
   }
   puts("Checked price guards and both interpolation corrections.");fflush(stdout);
   // Restrict operation count before signed 64-bit accumulation.
   I cnt=0;
   for(int k=0;k<=S;k++)cnt+=K[k].size()+D[k].size();
   require(cnt<200000);
   I best=100*Q;int sr=-1,pr=-1;
   #pragma omp parallel for num_threads(2) schedule(dynamic,1)
   for(int i=0;i<=S;i++){
      vector<I> F(P+1,bound(n,i,amount));
      for(int k=0;i&&k<=i;k++){
        const auto &v=C[i-k];
        for(auto &a:(k==i?D[k]:K[k])){
           int j=0;
           for(;j<P-a.l;j++)F[j]+=a.value(v[j+a.l]);
           I end=a.value(v[P]);
           for(;j<=P;j++)F[j]+=end;
        }
      }
      I score=100*Q;int at=-1;
      for(int j=0;j<=P;j++){
         I y=H[i][j],p=max<I>(0,max(H[i][max(0,j-1)]-y,y-H[i][min(P,j+1)]));
         W x=W(4*j*y+p)*Q; I q=4*m*H0;
         I gap=F[j]-I(x/q+(x>0&&x%q!=0));
         if(gap<score){score=gap;at=j;}
      }
      if(score<0){
          printf("violation at row %d column %d deficit %.10g\n",i,at,-double(score)/Q);
          fflush(stdout);exit(1);
      }
      #pragma omp critical
      if(score<best){best=score;sr=i;pr=at;}
   }
   printf("Least certified node slack %lld/2^34 at row %d column %d\n",static_cast<long long>(best),sr,pr);
   printf("PASS: c <= -%d/1000000, %lld nodal inequalities.\n",amount,(long long)(S+1)*(P+1));
}

