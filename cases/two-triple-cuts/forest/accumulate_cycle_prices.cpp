#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using I=long long;
int main(int argc,char **argv) {
  int nm,nr; if(argc!=2 || !(cin>>nm>>nr) || nm<=0 || nm>10000 || nr<=0 || nr>52*52*52*4)return 2;
  vector<int> rev(nr);
  for(int&v:rev)if(!(cin>>v)||v<0||v>=nr)return 2;
  for(int i=0;i<nr;i++)if(rev[rev[i]]!=i)return 2;
  vector<vector<pair<int,I>>> coeff(nm);
  for(auto& e:coeff) {
    int n;cin>>n;
    if(cin.fail()||n<0||n>nr)return 2;
    for(int j=0;j<n;j++) {
      int k;I x;cin>>k>>x;
      if(cin.fail()||k<0||k>=nr||x<=0)return 2;
      e.emplace_back(k,x);
    }
  }
  ifstream f(argv[1]); int nt;f>>nt;
  if(nt!=1575)return 2;
  map<pair<int,int>,I> maxima;
  for(int type=0;type<nt;type++){
    int squares,sixes,n;f>>squares>>sixes>>n;
    if(f.fail()||n<0||n>nm)return 2;
    vector<__int128> cost(nr);
    for(int j=0;j<n;j++){
      int k;I w;f>>k>>w;
      if(f.fail()||k<0||k>=nm||w<=0||w>(1LL<<26))return 2;
      for(auto [i,p]:coeff[k])cost[i]+=(__int128)p*w;
    }
    __int128 combined=0;
    for(int i=0;i<nr;i++)combined+=min(cost[i],cost[rev[i]]);
    if(combined<0||combined>(1LL<<60))throw logic_error("integer bound");
    auto&mx=maxima[{squares,sixes}];mx=max(mx,(I)combined);
  }
  for(auto [key,x]:maxima)cout<<key.first<<' '<<key.second<<' '<<x<<'\n';
}
