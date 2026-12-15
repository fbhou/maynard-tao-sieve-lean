// Factorial contraction for symmetric polynomials in up to 10 variables.
// Inputs contain one representative of each permutation orbit.
// Given two arrays of monomial coefficients u,v, group
//     sum_{a,b} u_a v_b (a+b)!
// by exterior powers and |a|+|b|+d in the integrated variables.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
#ifndef CONTRACTION_DIM
#define CONTRACTION_DIM 8
#endif
static_assert(CONTRACTION_DIM>=1 && CONTRACTION_DIM<=10);
using I=array<int,CONTRACTION_DIM>;
using Z=mpz_class;
constexpr int M=100;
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
    static Poly empty;
    auto it=p.find(a);
    return it==p.end()?empty:it->second;
}
static int load(int k,Table& h){
    int n;cin>>n;check(bool(cin)&&n>0);
    int D=0;
    for(int i=0;i<n;i++){
        int t=0;I a={};
        for(int j=0;j<k;j++){int x; cin>>x;check(0<=x&&x<50);t=M*t+x;}
        Z g=1;
        for(int j=0;j<d;j++){
            cin>>a[j];check(a[j]>=0&&a[j]<=48);
            for(int l=2;l<=a[j];l++)g*=l;
        }
        check(is_sorted(a.begin(),a.begin()+d));
        Z v;cin>>v;check(bool(cin));
        int u=degree(a);D=max(D,u);check(D<=48);
        if(v!=0)h[a].push_back({t,u,v*g});
    }
    return D;
}
// F_g(m)=sum_{|a|=m} u_a a! binom(a,g).
// For m>|g|, sum_i (g_i+1) F_{g+e_i}(m)=(m-|g|) F_g(m).
static Poly transform(const I& a,const Table &raw,const Table &higher){
    map<int,Z> r;
    int s=degree(a);
    for(int i=0;i<d;){
        int j=i+1;
        while(j<d&&a[j]==a[i])j++;
        I b=a;b[j-1]++;
        for(auto &w:get(higher,b)){
            auto &v=r[w.t*M+w.j];
            mpz_addmul_ui(v.get_mpz_t(),w.v.get_mpz_t(),(a[i]+1)*(j-i));
        }
        i=j;
    }
    Poly out=get(raw,a);
    out.reserve(out.size()+r.size());
    for(auto &[key,z]:r)if(z!=0){
        int m=key%M;check(m>s&&mpz_divisible_ui_p(z.get_mpz_t(),m-s));
        mpz_divexact_ui(z.get_mpz_t(),z.get_mpz_t(),m-s);
        out.push_back({key/M,m,move(z)});
    }
    return out;
}
static void gen(int i,int v,int m,I &a,vector<I>& out){
    if(i==d-1){if(m>=v){a[i]=m;out.push_back(a);}return;}
    for(int j=v;j*(d-i)<=m;j++){a[i]=j;gen(i+1,j,m-j,a,out);}
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int k,l;cin>>d>>k>>l;
    check(bool(cin)&&1<=d&&d<=CONTRACTION_DIM&&0<=k&&k<=2&&0<=l&&l<=2);
    Table p,q,u,v;
    int D=load(k,p),E=load(l,q);
    int nd=(k+l==4?2:k+l);
    int m=1;for(int j=0;j<nd;j++)m*=M;
    int b=1;for(int j=0;j<l;j++)b*=M;
    vector<vector<Z>> out(m);
    for(int s=max(D,E);s>=0;s--){
        vector<I> g; I a={};
        gen(0,0,s,a,g);
        Table x,y;
        for(auto &f:g){
            if(s<=D)x[f]=transform(f,p,u);
            if(s<=E)y[f]=transform(f,q,v);
            if(s>min(D,E))continue;
            // (a+b)! = a! b! sum_{g<=a,b} binom(a,g)binom(b,g).
            int e=mult(f);
            for(auto &r:x[f]){
                Z ww=r.v*e;
                for(auto &t:y[f]){
                    int code=(k+l==4?(r.t/M+t.t%M)*M+(r.t%M+t.t/M):r.t*b+t.t);
                    auto &z=out[code];
                    if(z.empty())z.resize(D+E+d+1);
                    mpz_addmul(z[d+r.j+t.j].get_mpz_t(),ww.get_mpz_t(),t.v.get_mpz_t());
                }
            }
        }
        u.swap(x);v.swap(y);
    }
    for(int i=0;i<m;i++)for(size_t j=0;j<out[i].size();j++)
       if(out[i][j]!=0)cout<<i<<' '<<j<<' '<<out[i][j]<<'\n';
}
