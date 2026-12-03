// Numerical forest bounds for the shared-pair moment certificate.
#define WILD_NUMBER_FOREST_LIBRARY
#include "check.cpp"

Int regionalCap(Model &model, int q, int reserve, vector<Int>* byCount=nullptr) {
  if(byCount){
    const auto roots=model.reg[q].v;
    byCount->assign(roots.hi+1,-1);
    for(Int v=roots.lo;v<=roots.hi;v++){
      auto value=model.rootAvoid[q][v];
      if(value.lo<=value.hi)(*byCount)[v]=value.hi;
    }
  }
  if (!q) return unit;
  Int cap = model.disjointSum(q,0,0).p.hi;
  if (q < reserve+12) return cap;
  auto region=model.reg[q];
  Int wedges=model.normalized({0,model.maxW(q,region.v.lo,region.b)},q,3).hi;
  auto rest=model.disjointSum(q-9,0,0).p;
  cap=min(cap,model.disjointSum(q,2,0).p.hi+prod({0,ceilDiv(wedges,2)},rest).hi);
  if (q < reserve+24) return cap;

  // Improve the ordinary degree-two and degree-four NBC upper bounds by
  // keeping the regional rooted-triple and clean six-subdivision counts.
  Int best=0;
  const int ordinary=(q-reserve)/3;
  for (Int v=region.v.lo;v<=region.v.hi;v++){
    auto roots=model.rootAvoid[q][v];
    if (roots.lo>roots.hi) continue;
    auto limits=model.subdivisionRange(q,v);
    Int lo=limits.lo, hi=limits.hi;
    if (hi<lo) continue;
    const Int bins=min(Int(64),hi-lo+1);
    Int fixedCount=0;
    for(Int k=0;k<bins;k++){
      Range b={lo+(hi-lo+1)*k/bins,lo+(hi-lo+1)*(k+1)/bins-1};
      Int w=model.normalized({0,model.maxW(q,v,b)},q,3).hi;
      Int half=ceilDiv(w,2);
      auto first=model.weightedSum(model.disjointSum(q-6,2,1),q,v,b,1);
      Int upper=min(roots.hi,roots.hi-first.lo+prod({0,half},rest).hi);
      auto four=model.weightedSum(model.disjointSum(q-6,4,1),q,v,b,1);
      Int extra=prod({0,half},model.disjointSum(q-9,2,0).p).hi;
      // Five-vertex Cayley trees and pairs of three-vertex wedges are
      // the remaining positive possibilities. Four-vertex trees enter negatively.
      // The sign of the residual degree-one disjoint-edge sum is tested
      // explicitly before dropping the negative four-vertex-tree contribution.
      Int trees4=ceilDiv(Wide(w)*model.deg(q-6)*(ordinary-3),choose3(q-9));
      trees4=ceilDiv(Wide(trees4)*16,24);
      extra-=prod({0,trees4},model.disjointSum(q-12,1,0).p).lo;
      Int walk=w;
      for (int j=4;j<=5;j++)
        walk=ceilDiv(Wide(walk)*model.deg(q-3*(j-2))*(ordinary-j+1),choose3(q-3*(j-1)));
      extra+=prod({0,ceilDiv(Wide(walk)*125,120)},model.disjointSum(q-15,0,0).p).hi;
      int qr=q-9;
      Int w2=model.normalized({0,model.maxW(qr,model.reg[qr].v.lo,model.reg[qr].b)},qr,3).hi;
      extra+=prod(prod({0,half},{0,ceilDiv(w2,4)}),model.disjointSum(q-18,0,0).p).hi;
      fixedCount=max(fixedCount,min(upper,roots.hi-four.lo+extra));
    }
    best=max(best,fixedCount);
    if(byCount)(*byCount)[v]=fixedCount;
  }
  return min(cap,best);
}

#ifndef WILD_NUMBER_SOCKET_PAIR_LIBRARY
int main(int argc,char **argv){
  if(argc!=5 && argc!=6)throw logic_error("supply mode, reserve, lower X and upper X");
  const string mode=argv[1];
  const int reserve=stoi(argv[2]);
  const Range x={stoi(argv[3]),stoi(argv[4])};
  const int dupMax=argc==6?stoi(argv[5]):0;
  if(dupMax<0 || dupMax>10000 || x.lo<58650 || x.hi>117300+10*dupMax || x.lo>x.hi)
    throw logic_error("invalid X or D interval");
  const Range dup={0,dupMax};
  const Range spoil={max(Int(0),x.lo-10*dupMax),x.hi};
  auto types=census(51);
  Model model(51,{1275,1275},dup,x,spoil,mode=="caps" ? 48 : 128,
              readTables(51,reserve),types,reserve);
  if(mode=="caps"){
    for(int q=reserve;q<=51;q+=3)cout<<q<<' '<<regionalCap(model,q,reserve)<<'\n';
  }else if(mode=="long"){
    ifstream in("p9.txt");
    Rule rule;
    if(!(in>>rule.lo>>rule.hi)||rule.lo!=1275||rule.hi!=1275)
      throw logic_error("missing singleton price");
    for(auto &v:rule.p)if(!(in>>v))throw logic_error("short price row");
    rule.prepare(types);
    cout<<model.shortAvoidance(1275,dup,x,true).lo<<' '<<rule.longUpper(model,1275,dup,x)<<'\n';
  }else throw logic_error("unknown mode");
}
#endif
