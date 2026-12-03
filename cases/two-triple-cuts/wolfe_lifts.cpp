// Test all normalized lifts of Wolfe's starter and keep a witness for each root orbit.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using Edge = array<int,2>;
using Factor = array<Edge,26>;
using Palette = array<Factor,51>;
using Blocks = array<int,52>;
using Mask = uint32_t;
constexpr array<Edge,24> starter = {{{2,29},{3,35},{4,16},{5,33},{6,43},{7,15},{8,19},{9,30},
  {10,41},{11,46},{12,17},{13,20},{14,28},{18,38},{21,27},{22,23},
  {24,48},{25,34},{26,36},{31,47},{32,49},{37,39},{40,44},{42,45}}};
constexpr array<int,3> roots={0,50,51};

vector<Mask> liftMasks() {
  array<Mask,25> pivot{};
  array<Mask,13> eq{};
  for (auto [a,b]:starter) {
    int d=(b-a)%25;
    eq[min(d,25-d)] ^= (Mask(1)<<(a%25)) ^ (Mask(1)<<(b%25));
  }
  for(auto row:eq) while (row) {
    int i=bit_width(row)-1;
    if(pivot[i]) row^=pivot[i]; else {pivot[i]=row;break;}
  }
  vector<Mask> span{0};
  for(int i=0;i<25;i++) if(!pivot[i]){
    Mask v=Mask(1)<<i;
    for(int j=0;j<25;j++) if(popcount(v & pivot[j])%2) v|=Mask(1)<<j;
    auto k=span.size();
    for(size_t n=0;n<k;n++)span.push_back(span[n]^v);
  }
  erase_if(span,[](auto s){return s & (Mask(1)<<24);});
  sort(span.begin(),span.end());
  if (span.size()!=4096) throw logic_error("lift dimension");
  return span;
}
Palette palette(Mask s) {
  auto flip=[s](int v){return v<50 && (s>>(v%25)&1) ? (v+25)%50 : v;};
  auto shift=[](int v,int k){return v<50 ? (v+k)%50 : v;};
  auto add=[&](int a,int b,int k){return Edge{shift(flip(a),k),shift(flip(b),k)};};
  Palette p{};
  for(int k=0;k<50;k++){
    for(int j=0;j<24;j++)p[k][j]=add(starter[j][0],starter[j][1],k);
    p[k][24]=add(0,50,k);p[k][25]=add(1,51,k);
  }
  for(int j=0;j<25;j++)p[50][j]={j,j+25};
  p[50][25]={50,51};
  array<array<bool,52>,52> used{};
  for(auto &f:p) {
    uint64_t vertices=0;
    for(auto [a,b]:f) {
      if(a>b)swap(a,b);
      if(a==b||used[a][b])throw logic_error("repeated edge");
      used[a][b]=true;
      vertices|=(uint64_t(1)<<a)|(uint64_t(1)<<b);
    }
    if(popcount(vertices)!=52)throw logic_error("not a matching");
  }
  return p;
}
uint64_t nextWord(uint64_t &x){
  x+=0x9e3779b97f4a7c15ULL;
  auto z=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
  z=(z^(z>>27))*0x94d049bb133111ebULL;
  return z^(z>>31);
}
Blocks partition(int r,int trial){
  array<int,51> order{};
  int i=0;
  for(int v=0;v<52;v++)if(v!=r)order[i++]=v;
  uint64_t state=uint64_t(trial)*53+r;
  for(int k=50;k>0;k--)swap(order[k],order[nextWord(state)%(k+1)]);
  Blocks b{};b[r]=-1;
  for(int k=0;k<51;k++)b[order[k]]=k/3;
  return b;
}
bool connects(const Factor &f,const Blocks &b) {
  array<int,17> parent;
  iota(parent.begin(),parent.end(),0);
  auto root=[&](int i){
    while(parent[i]!=i){parent[i]=parent[parent[i]];i=parent[i];}
    return i;
  };
  int pieces=17;
  for(auto [a,z]:f){
    int x=b[a],y=b[z];
    if(x<0||y<0)continue;
    x=root(x); y=root(y);
    if(x!=y){parent[x]=y;if(--pieces==1)return true;}
  }
  return false;
}
int main(int argc,char **argv){
  if(argc!=2)throw runtime_error("expected a receipt output path");
  ofstream receipt(argv[1]);
  if(!receipt)throw runtime_error("cannot open output");
  constexpr int limit=1024;
  array<vector<Blocks>,3> candidates;
  for(int i=0;i<3;i++) for(int t=0;t<limit;t++)candidates[i].push_back(partition(roots[i],t));
  array<int,3> maxima{};
  auto masks=liftMasks();
  for(auto mask:masks){
    auto p=palette(mask);receipt<<mask;
    for(int i=0;i<3;i++){
      int t=0;
      while(t<limit&&!all_of(p.begin(),p.end(),[&](auto &f){return connects(f,candidates[i][t]);}))t++;
      if(t==limit)throw runtime_error("witness budget exhausted at mask "+to_string(mask));
      receipt<<' '<<t;maxima[i]=max(maxima[i],t);
    }
    receipt<<'\n';
  }
  if(!receipt)throw runtime_error("incomplete output");
  cout<<"Checked "<<masks.size()<<" normalized lifts and "<<3*masks.size()<<" marked orbit representatives. Largest trial indices "<<maxima[0]<<" "<<maxima[1]<<" "<<maxima[2]<<".\n";
}
