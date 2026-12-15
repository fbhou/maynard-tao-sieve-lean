// Factorial contraction. Mode 1 groups the two exponents on the same
// exterior variable. A marked position can be generated directly from an
// orbit list when requested, without duplicating the raw coefficient table.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
#include <omp.h>
using namespace std;
using I=array<unsigned char,12>;
using Z=mpz_class;
constexpr int M=128, maxdeg=56;
static int d;
static void check(bool ok){if(!ok){cerr<<"invalid contraction\n";exit(1);}}
static int degree(const I& a){return accumulate(a.begin(),a.end(),0);}
static int mult(const I& a){
    int n=1,r=0;
    for(int i=0;i<d;i++){
        r=i&&a[i]==a[i-1]?r+1:1;
        n=n*(i+1)/r;
    }
    return n;
}
struct Term{int t,j;Z v;};
using Poly=vector<Term>;
using Table=map<I,Poly>;
static const Poly& get(const Table& p,const I& a){
    static const Poly empty;
    auto it=p.find(a);
    return it==p.end()?empty:it->second;
}
static array<Z,maxdeg+1> fac;
struct Source{
    int D=0;bool extra=false;
    Table raw;
    void load(int k,int mark){
        int n;cin>>n;check(bool(cin)&&n>0);
        check(mark>=0 && mark<=1 && mark<=k && d+mark<=12);
        extra=mark;
        for(int i=0;i<n;i++){
            int t=0;I a={};
            for(int j=0;j<k-mark;j++){
                int x;cin>>x;check(bool(cin)&&0<=x&&x<=maxdeg);
                t=M*t+x;
            }
            Z g=1;
            for(int j=0;j<d+mark;j++){
                int h;cin>>h;check(bool(cin)&&0<=h&&h<=maxdeg);
                a[j]=(unsigned char)h;
                g*=fac[h];
            }
            check(is_sorted(a.begin(),a.begin()+d+mark));
            Z v;cin>>v;check(bool(cin));
            int u=degree(a);D=max(D,u);check(D<=maxdeg);
            if(v!=0)raw[a].push_back({t,u,v*g});
        }
    }
    Poly base(const I& a,int s)const{
        if(!extra)return get(raw,a);
        Poly out;
        // For each admissible value of the marked exponent there is just
        // one sorted tuple on the original list.
        for(int t=0;t<=D-s;t++){
            I b=a;b[d]=(unsigned char)t;
            for(int i=d;i>0&&b[i-1]>b[i];--i)swap(b[i-1],b[i]);
            for(auto &v:get(raw,b)){
                check(mpz_divisible_p(v.v.get_mpz_t(),fac[t].get_mpz_t()));
                Z u;
                mpz_divexact(u.get_mpz_t(),v.v.get_mpz_t(),fac[t].get_mpz_t());
                out.push_back({M*v.t+t,s,move(u)});
            }
        }
        return out;
    }
};
struct Cell{
    vector<Z> acc;
    vector<unsigned char> used;
    vector<unsigned> idx;
    void transform(Poly &out,const I& a,const Source& src,const Table& higher){
        int s=degree(a);
        out=src.base(a,s);
        idx.clear();
        for(int i=0;i<d;){
            int j=i+1;
            while(j<d&&a[j]==a[i])j++;
            I b=a;b[j-1]++;
            for(auto &w:get(higher,b)){
                unsigned h=w.t*M+w.j;
                if(h>=acc.size()){
                    size_t n=max((size_t)h+1,acc.size()*2);
                    acc.resize(n);used.resize(n);
                }
                if(!used[h]){used[h]=1;idx.push_back(h);}
                mpz_addmul_ui(acc[h].get_mpz_t(),w.v.get_mpz_t(),(a[i]+1)*(j-i));
            }
            i=j;
        }
        out.reserve(out.size()+idx.size());
        for(auto key:idx){
            auto &z=acc[key];
            if(z!=0){
                int m=key%M;check(m>s&&mpz_divisible_ui_p(z.get_mpz_t(),m-s));
                mpz_divexact_ui(z.get_mpz_t(),z.get_mpz_t(),m-s);
                out.push_back({int(key/M),m,move(z)});
                z=0;
            }
            used[key]=0;
        }
    }
};
static void gen(int i,int v,int m,I &a,vector<I>& out){
    if(i==d-1){if(m>=v){a[i]=m;out.push_back(a);}return;}
    for(int j=v;j*(d-i)<=m;j++){a[i]=j;gen(i+1,j,m-j,a,out);}
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int k,l,s1,s2,same,mode,nt;
    cin>>d>>k>>l>>s1>>s2>>same>>mode>>nt;
    check(bool(cin)&&1<=d&&d<=12&&0<=k&&k<=2&&0<=l&&l<=2&&0<nt&&nt<=8);
    check(!same || (k==l && s1==s2));
    check((mode==0&&k+l!=3)||(mode==1&&k==2&&l==1));
    fac[0]=1;for(int j=1;j<=maxdeg;j++)fac[j]=fac[j-1]*j;
    Source p,q; Table u,v;
    p.load(k,s1);if(!same)q.load(l,s2);
    int D=p.D,E=same?D:q.D;
    int nd=min(2,k+l);
    int m=1;for(int j=0;j<nd;j++)m*=M;
    int b=1;for(int j=0;j<l;j++)b*=M;
    using Result=vector<vector<Z>>;
    vector<Result> outs(nt,Result(m));
    vector<Cell> acc(nt);
    auto ax1=[](Table& tab, const vector<I>& g,vector<Poly*>& store){
        for(auto &a:g)store.push_back(&tab[a]);
    };
    for(int s=max(D,E);s>=0;s--){
        vector<I> g; I a={};
        gen(0,0,s,a,g);
        Table x,y;
        vector<Poly*> xx,yy;
        if(s<=D)ax1(x,g,xx);if(!same && s<=E)ax1(y,g,yy);
        #pragma omp parallel for num_threads(nt) schedule(dynamic,32)
        for(int i=0;i<(int)g.size();i++){
            int h=omp_get_thread_num();
            auto& f=g[i]; auto &out=outs[h];
            if(s<=D)acc[h].transform(*xx[i],f,p,u);
            if(!same&&s<=E)acc[h].transform(*yy[i],f,q,v);
            if(s>min(D,E))continue;
            int e=mult(f);
            auto &a1=*xx[i];
            auto &a2=same?a1:*yy[i];
            for(auto &r:a1){
                Z ww=r.v*e;
                for(auto &t:a2){
                    int code=mode==1?(r.t%M)*M+(r.t/M+t.t):
                       (k+l==4?(r.t/M+t.t%M)*M+(r.t%M+t.t/M):r.t*b+t.t);
                    auto &z=out[code];
                    if(z.empty())z.resize(D+E+d+1);
                    mpz_addmul(z[d+r.j+t.j].get_mpz_t(),ww.get_mpz_t(),t.v.get_mpz_t());
                }
            }
        }
        u.swap(x);v.swap(y);
    }
    for(int i=0;i<m;i++)for(int j=0;j<=D+E+d;j++){
        Z c;
        for(int v=0;v<nt;v++)if(!outs[v][i].empty())c+=outs[v][i][j];
        if(c!=0)cout<<i<<' '<<j<<' '<<c<<'\n';
    }
}
