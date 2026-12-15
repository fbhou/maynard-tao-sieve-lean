// Ordinary bivariate square, with arbitrary precision signed coefficients.
// Compile with g++ -std=c++17 -O3 square.cpp -lgmpxx -lgmp -o square
#include <gmpxx.h>
#include <vector>
#include <iostream>
using namespace std;
struct Entry {int i,j; mpz_class c;};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int n=0,m=0;cin>>n;
    vector<Entry> t(n);
    for(auto &a:t){if(!(cin>>a.i>>a.j>>a.c))return 1;
       if(a.i<0||a.j<0||a.i>150||a.j>150)return 2;
       m=max(m,max(a.i,a.j));}
    int l=2*m+1;
    vector<mpz_class> out(l*l);
    for(auto &a:t)for(auto &b:t){
       auto &v=out[(a.i+b.i)*l+(a.j+b.j)];
       mpz_addmul(v.get_mpz_t(),a.c.get_mpz_t(),b.c.get_mpz_t());
    }
    for(int i=0;i<l;i++)
      for(int j=0;j<l;j++)if(out[i*l+j]!=0)
        cout<<i<<' '<<j<<' '<<out[i*l+j]<<'\n';
}

