// Exact factorial contractions for the simplex integral of a product.
// Usage: g++ -O3 -std=c++17 axis.cpp -lgmpxx -lgmp -o axis
// Exponent tags do not count towards the integral. The retained suffix
// is integrated in d dimensions. Output denominators are applied in Python.
#include <gmpxx.h>
#include <cstdlib>
#include <vector>
#include <iostream>
#include <algorithm>
using namespace std;
struct Item {
    int power[5],tag,total;
    mpz_class c;
};
static constexpr int M=80;
static void check(bool ok){if(!ok){cerr<<"bad input\n";exit(2);}}
vector<Item> load(int d,int k){
    int n;cin>>n;check(n>0);
    vector<Item> a(n);
    for(auto &v:a){
        v.tag=0;v.total=0;
        for(int i=0;i<k;i++){
            int x;cin>>x;check(x>=0&&x<M);
            v.tag=M*v.tag+x;
        }
        for(int i=0;i<d;i++){
            cin>>v.power[i];v.total+=v.power[i];check(v.power[i]>=0);
        }
        check(v.total<=38);
        cin>>v.c;check(bool(cin));
    }
    sort(a.begin(),a.end(),[d](const Item &p,const Item &q){
        for(int i=0;i<d;i++)if(p.power[i]!=q.power[i])return p.power[i]<q.power[i];
        return p.tag<q.tag;
    });
    return a;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int d,k,l;cin>>d>>k>>l;
    check(d>=1&&d<=4&&k>=0&&l>=0&&k+l<=4);
    auto A=load(d,k),B=load(d,l);
    if(k+l==4){
        check(k==2&&l==2);
        for(auto &x:A)check(x.tag/M<40 && x.tag%M<40);
        for(auto &x:B)check(x.tag/M<40 && x.tag%M<40);
    }
    int s=1,t=1,N=1;
    int rad=1;
    for(auto &x:A)for(int i=0;i<d;i++)rad=max(rad,1+x.power[i]);
    int v=0;
    for(auto &x:B)for(int i=0;i<d;i++)v=max(v,x.power[i]);
    rad+=v;
    for(int i=0;i<d;i++)s*=rad;
    for(int i=0;i<l;i++)t*=M;
    for(int i=0;i<min(k+l,3);i++)N*=M;
    vector<mpz_class> factorial(M);
    factorial[0]=1;
    for(int i=1;i<M;i++)factorial[i]=i*factorial[i-1];
    vector<mpz_class> factors(s);
    for(int i=0;i<s;i++){
        int m=i,k0=0;
        for(int j=0;j<d;j++){k0+=m%rad;m/=rad;}
        if(k0>76)continue;
        factors[i]=1;m=i;
        for(int j=0;j<d;j++){factors[i]*=factorial[m%rad];m/=rad;}
    }
    // Use sparse outer blocks of M consecutive output integers.
    vector<vector<mpz_class>> out(N);
    mpz_class tmp;
    for(auto &x:A)for(auto &y:B){
        int p=0;
        for(int i=0;i<d;i++)p=rad*p+x.power[i]+y.power[i];
        int h=x.tag*t+y.tag;
        if(k+l==4){
            check(k==2&&l==2);
            h=(x.tag/M+y.tag%M)*M+(x.tag%M+y.tag/M);
        }
        auto &b=out[h];
        if(b.empty())b.resize(M);
        int j=x.total+y.total+d;
        check(j<M);
        mpz_mul(tmp.get_mpz_t(),x.c.get_mpz_t(),factors[p].get_mpz_t());
        mpz_addmul(b[j].get_mpz_t(),tmp.get_mpz_t(),y.c.get_mpz_t());
    }
    for(int i=0;i<N;i++)if(!out[i].empty())for(int j=0;j<M;j++)if(out[i][j]!=0){
        cout<<i<<' '<<j<<' '<<out[i][j]<<'\n';
    }
}

