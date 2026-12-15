// Integer polynomial squares combined with positive weights.
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <cstdlib>
using namespace std;
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int n,d;
    if(!(cin>>n>>d)||n<1||d<1||n>200||d>2000)return 1;
    vector<mpz_class> u(d),v(2*d-1);
    for(int k=0;k<n;k++){
        int w;cin>>w;
        if(w!=2*k+1)return 2;
        for(auto &x:u)if(!(cin>>x))return 3;
        mpz_class c;
        for(int i=0;i<d;i++)if(u[i]!=0){
            c=w*u[i];
            mpz_addmul(v[i+i].get_mpz_t(),c.get_mpz_t(),u[i].get_mpz_t());
            c*=2;
            for(int j=0;j<i;j++)if(u[j]!=0)
                mpz_addmul(v[i+j].get_mpz_t(),c.get_mpz_t(),u[j].get_mpz_t());
        }
    }
    for(auto &x:v)cout<<x<<'\n';
}

