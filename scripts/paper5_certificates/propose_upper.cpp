// Generates test data for verify_upper.cpp. No inequality is certified here.
// Usage: propose_upper 360 220 -0.25765 7 0.00002 1.09 10 TABLE.bin
// The table consists of native binary doubles in row-major order.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <ctime>
#include <map>
#include <tuple>
#include <cstring>
using namespace std;
struct Kernel {
    int k,l;
    double a,b,v,u,tt;
    double apply(double h)const{
        return v*h/(1+(h>=0?u:tt)*h);
    }
};
int n,m,S,P;
double d=-.258;
vector<vector<Kernel>> kernel,full;
void prepare(){
    // Each k loss cell [k/n,(k+1)/n]. On that cell define four weights.
    kernel.resize(S);
    for(int k=0;k<S;k++){
        double a=sqrt(double(k)/n),b=sqrt(double(k+1)/n);
        for(int l=max(0,int(m*a*a*a)-1);l<=int(m*b*b*b)+1;l++){
            double x=max(a,cbrt(double(l)/m)), y=min(b,cbrt(double(l+1)/m));
            if(x+1e-12>=y)continue;
            double z=(x+y)*.5,w=(y-x)*.5;
            double u[2][2]={},v[2][2]={};
            for(int h:{-1,1})for(int e:{-1,1}){
                double t=z+w*h*sqrt((3.+2*e*sqrt(6./5))/7);
                double weight=w*(18-e*sqrt(30))/18;
                double r=n*t*t-k,p=m*t*t*t-l;
                for(int k1=0;k1<2;k1++)for(int l1=0;l1<2;l1++){
                    double g=weight*(k1?r:1-r)*(l1?p:1-p);
                    v[k1][l1]+=g;u[k1][l1]+=t*g;
                }
            }
            for(int k1=0;k1<2;k1++)for(int l1=0;l1<2;l1++)if(v[k1][l1]>1e-18)
                kernel[k].push_back({k+k1,l+l1,x,y,v[k1][l1],u[k1][l1]/v[k1][l1]});
        }
    }
}
void combine(){
 full.resize(S+1);
 for(int i=0;i<=S;i++){
    for(int h=0;h<2;h++){
        map<int,Kernel> m0;
        auto fill=[&](const Kernel &r){
            if(r.k!=i)return;
            auto &c=m0[r.l];
            if(!c.v){c.a=r.a;c.b=r.b;c.k=r.k;c.l=r.l;}
            c.a=min(c.a,r.a);c.b=max(c.b,r.b);
            c.v+=r.v;c.u+=r.u*r.v;
        };
        if(i)for(auto&r:kernel[i-1])fill(r);
        if(!h&&i<S)for(auto&r:kernel[i])fill(r);
        vector<Kernel> z;
        for(auto [_,r]:m0){
            r.u/=r.v;
            double e=max(1.25,min(8.,r.l/double(m))/1.2);
            if(e<=r.b){puts("support");exit(1);}
            r.tt=r.u+(r.b-r.u)*(r.u-r.a)/(e-(r.b+r.a-r.u));
            z.push_back(r);
        }
        if(!h)full[i]=z;
        else if(i)kernel[i-1]=z; // stored only loss i at end point
    }
 }
}
double bound_s(int i){
    if(!i)return log(n)+.35+d;
    double z=double(i)/n;
    double w=1./(8*max(1,i-1)*max(1,i-1));
    return z-1-log(z)+d-(i<=2?.08:w);
}
using row=vector<double>;
vector<row> H,C,B,Ldiff,Lpen;
double cap=10,factor=1,eps=5e-6;
double tail(int i){return i==0?.05:(i>3*n?0:-.55/8);}
double slope(int i,int j){
    double r1=H[i][j];
    if(j==0||j==P)return 0;
    return max(0.,.5*(H[i][j-1]+H[i][j+1])-r1);
}
double lc(int i,int j){
    if(j==0)return max(0.,H[i][j]-H[i][j+1])/(4*m);
    if(j==P)return max(0.,H[i][j-1]-H[i][j])/(4*m);
    return max(0.,max(H[i][j-1]-H[i][j],H[i][j]-H[i][j+1]))/(4*m);
}
void setC(int i){
    for(int j=0;j<=P;j++){
        B[i][j]=H[i][j]-slope(i,j);
        if(j==P)B[i][j]-=.5*max(0.,H[i][j-1]-H[i][j]);
        if(i==0&&j)B[0][j]=min(B[0][j-1],B[0][j]);
        if(i==1)B[1][j]=min(B[1][j],B[0][j]);
        if(i){
            C[i-1][j]=B[i-1][j]-max(0.,.5*(B[max(0,i-2)][j]+B[i][j])-B[i-1][j]);
        }
    }
}
row integrate(int i,const row &ci,int from=0){
    row b(P+1,bound_s(i));
    for(int k=from;k<=i && i!=0;k++)for(auto &a: k==i?kernel[i-1]:full[k]){
        auto &v=a.k==0?ci:C[i-a.k];
        double end=a.apply(v[P]);
        int j=0;
        if(a.l<P){
            #pragma omp simd
            for(int t=0;t<P-a.l;t++)b[t]+=a.apply(v[t+a.l]);
            j=P-a.l;
        }
        for(;j<=P;j++)b[j]+=end;
    }
    return b;
}
double check(int runs,int id){
    double st=1e8;int stx=0,sty=0,code=0; double maxh=0;
    for(int i=0;i<=S;i++){
        row F=integrate(i,C[i]);
        for(int j=0;j<=P;j++){
            double h=H[i][j],v=j/double(m);
            double z=F[j]-lc(i,j)-v*h;
            int c=0;
            if(h<0){
                double p=min(j+1,P)/double(m);
                double f=min(p*h+.56,cbrt(p)*h+.875);
                if(f<z){z=f;c=1;}
            }
            if(C[i][j]<0){
                if(C[i][j]<max(-.799999,-1.199999/max(1e-9,v))){z=-1;c=8;}
                double y=1+cbrt(min(j+1,P)/double(m))*C[i][j];
                if(j==P)y=1+sqrt(5.)*C[i][j];
                if(y<z){z=y;c=2;}
            }
            if(i==0&&B[i][j]<-1e-9){z=-1;c=3;}
            if(i>=4*n&&j<=2*m&&h<-1e-9){z=-1;c=4;}
            if(z<st){st=z;stx=i;sty=j;code=c;}
            if(i==0&&j&&B[i][j]>B[i][j-1]+1e-10)maxh=max(maxh,B[i][j]-B[i][j-1]);
            if(i==0&&B[1][j]>B[0][j]+1e-10)maxh=max(maxh,B[1][j]-B[0][j]);
        }
    }
    printf("pass %d d=%.8f worst %.9g (s %.6g,p %.6g) [%d] h=%.8g bc=%.8g %.8g row0=%.5g  %.2fs\n",id,d,st,stx/double(n),sty/double(m),code,H[stx][sty],B[stx][sty],C[stx][sty],maxh,clock()*1./CLOCKS_PER_SEC);
    fflush(stdout);
    return st;
}
bool compute(int iter){
    double mx=1e7;
    int ia=0,ja=0;
    for(int i=0;i<S;i++){
        // sequential sweep. Delay on previous row estimated from previous iteration
        row F=integrate(i,H[i],1);
        C[i][P]=H[i][P]=tail(i);
        for(int j=P-1;j>=0;j--){
            double v=j/double(m), R=F[j]-Lpen[i][j]-eps;
            double upper=cap;
            if(v>5)upper=min(upper,tail(i)+(8-v)*.5);
            double lower=max(-cap,max(-.555/(v+1./m),-.865/cbrt(v+1./m)));
            auto diff=[&](double h){
                double z=R-v*h;
                if(i)for(auto &a:full[0]){
                    int jp=min(j+a.l,P);
                    if(a.l==0)z+=a.apply(h-Ldiff[i][j]);
                    else z+=a.apply(C[i][jp]);
                }
                return z;
            };
            if(diff(upper)<0){
                if(diff(lower)<0){
                    printf("fail it %d s %.6g p %.6g [%.6g,%.6g] F %.6g R %.6g del %.6g pen %.6g loss %.6g\n",iter,i/double(n),v,lower,upper,F[j],R,Ldiff[i][j],Lpen[i][j],diff(lower));
                    return false;
                }
                for(int k=0;k<37;k++){
                    double h=(upper+lower)/2;
                    if(diff(h)>0)lower=h;else upper=h;
                }
            }
            H[i][j]=upper;
            C[i][j]=upper-Ldiff[i][j];
            double test=1+cbrt(v)*upper;
            if(mx>test){mx=test;ia=i;ja=j;}
        }
        C[i][P]=H[i][P]-Ldiff[i][P];
        // rows i>=1: k>=1 queries C[i-1]... update after forecast
        setC(i);
    }
    setC(S);
    printf("new table min %.5g at %.5g %.5g\n",mx,ia/double(n),ja/double(m));
    return true;
}
int main(int argc,char**argv){
    if(argc!=9){fputs("Usage: propose_upper N M d sweeps margin damping cap TABLE.bin\n",stderr);return 2;}
    n=atoi(argv[1]);m=atoi(argv[2]);d=atof(argv[3]);
    if(n<100||n>1500||m<20||m>n||d>=0||d<-.265)return 2;
    S=5*n;P=8*m;
    int runs=argc>4?atoi(argv[4]):3;
    if(argc>5)eps=atof(argv[5]);
    if(argc>6)factor=atof(argv[6]);
    if(argc>7)cap=atof(argv[7]);
    H=C=B=Ldiff=Lpen=vector<row>(S+1,row(P+1));
    prepare();combine();
    for(int i=0;i<runs;i++){
        if(!compute(i))return 1;
        double ok=-1; if(i>=2||runs<=2)ok=check(runs,i);
        for(int t=0;t<=S;t++)for(int j=0;j<=P;j++){
            Ldiff[t][j]=factor*(H[t][j]-C[t][j]);
            Lpen[t][j]=factor*lc(t,j);
        }
        if(ok>1e-6||i+1==runs){
            auto f=fopen(argv[8],"wb"); if(!f)return 2;
            for(auto &h:H)if(fwrite(h.data(),sizeof(double),P+1,f)!=size_t(P+1))return 2;
            if(fclose(f))return 2;
            break;
        }
    }
}
