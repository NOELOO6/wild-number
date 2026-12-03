// Independent small-graph census. The output rows are compared to every
// signed-cycle transfer signature in check_socket_pair_moment.py.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
struct UF {
  int parent[20];
  UF(){iota(parent,parent+20,0);}
  int find(int x){while(x!=parent[x]) x=parent[x];return x;}
  void join(int x,int y){parent[find(x)]=find(y);}
};
struct Row {int triple,ordinary;};
vector<Row> shores(const vector<int>& pair,int hub,int first,int rest,bool exact){
  int n=int(pair.size())-1, root=1<<n;
  UF uf;
  for(int x=0;x<=n;x++)uf.join(x,pair[x]);
  for(int group:{first,rest})if(group)
    for(int x=0;x<n;x++)if(group>>x&1)uf.join(countr_zero(unsigned(group)),x);
  vector<int> comps(20);
  for(int x=0;x<=n;x++)comps[uf.find(x)]|=1<<x;
  vector<int> chunks;
  for(int block:comps)if(block){
    if(exact && !(block&hub))return {};
    chunks.push_back(block);
  }
  vector<Row> result;
  for(int subset=0;subset<(1<<chunks.size());subset++){
    int support=0;
    for(int i=0;i<int(chunks.size());i++)if(subset>>i&1)support|=chunks[i];
    int tri=support&hub;
    if(popcount(unsigned(tri))==3)result.push_back({tri,support&~root});
  }
  return result;
}
int main(int argc,char**argv){
 vector<int> lens;
 for(int i=1;i<argc;i++)lens.push_back(stoi(argv[i]));
 int n=2*accumulate(lens.begin(),lens.end(),0)-1, out=(1<<n)-1;
 if(n!=9&&n!=15)return 1;
 vector<int> c(n+1),d(n+1);
 // Vertex zero in the cycle representation is the root. Relabel it by n.
 auto id=[&](int v){return v==0?n:v-1;};
 int start=0;
 for(int k:lens){
  for(int j=0;j<k;j++){
   int x=id(start+2*j),y=id(start+2*j+1),z=id(start+2*((j+1)%k));
   c[x]=y;c[y]=x;d[y]=z;d[z]=y;
  }
  start+=2*k;
 }
 map<array<int,5>,long long> counts;
 auto frame=[&](int hub,int first,int second){
   auto left=shores(c,hub,first,second,false);
   auto right=shores(d,hub,first,second,true);
   for(auto a:left)for(auto b:right)
    if(popcount(unsigned(a.triple&b.triple))==2)
      counts[{popcount(unsigned(a.ordinary)),popcount(unsigned(b.ordinary)),
              popcount(unsigned(a.ordinary&b.ordinary)),a.ordinary>>d[n]&1,b.ordinary>>c[n]&1}]++;
 };
 for(int h=0;h<=out;h++)if(popcount(unsigned(h))==9){
  int outside=out^h;
  if(!outside)frame(h,0,0);
  else for(int t=outside;t;t=(t-1)&outside)
    if(popcount(unsigned(t))==3 && t<(outside^t))frame(h,t,outside^t);
 }
 for(auto [key,x]:counts){
  for(int k:key)cout<<k<<" ";
  cout<<x<<"\n";
 }
}
