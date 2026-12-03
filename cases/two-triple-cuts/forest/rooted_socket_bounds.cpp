// Numerical enclosures for the rooted/distinct socket-pair moment argument.
#define WILD_NUMBER_FOREST_LIBRARY
#define WILD_NUMBER_SOCKET_PAIR_LIBRARY
#include "hub_pair_bounds.cpp"


struct RootBox {
  Verification &data;
  vector<Rule> reverse;
  Int goal, worst=unit, tests=0, cells=0;

  Int charge(const vector<Rule> &rules, const Model &model, int m, Range d, Range x) const {
    Int best=numeric_limits<Int>::max();
    for (const auto &rule: rules)
      if (rule.lo<=m && m<=rule.hi) best=min(best,rule.longUpper(model,m,d,x));
    if (best==numeric_limits<Int>::max()) throw logic_error("missing long-component price");
    return best;
  }

  bool check(Model &model, int m, Range d, Range x) {
    if (!data.clip({m,m},d,x)) return true;
    auto margin=[&](Range dd,Range xx) {
      tests++;
      return model.shortAvoidance(m,dd,xx,true).lo
        -charge(data.rr,model,m,dd,xx)-charge(reverse,model,m,dd,xx);
    };
    Int p=margin(d,x);
    if (p>=goal) {worst=min(worst,p);return true;}
    Int md=(d.lo+d.hi)/2;
    Range dd={md,md},xx=x;
    if (data.clip({m,m},dd,xx)) {
      Int mx=(xx.lo+xx.hi)/2;
      if (margin(dd,{mx,mx})<goal) return false;
    }
    if (d.lo==d.hi && x.lo==x.hi) return false;
    if ((d.hi-d.lo)*12>x.hi-x.lo && d.lo<d.hi)
      return check(model,m,{d.lo,md},x) && check(model,m,{md+1,d.hi},x);
    Int mx=(x.lo+x.hi)/2;
    return check(model,m,d,{x.lo,mx}) && check(model,m,d,{mx+1,x.hi});
  }

  bool cover(Range m, Range d, Range x) {
    if (!data.clip(m,d,x))return true;
    Range f={max({Int(0),x.lo-10*d.hi,ceilDiv(data.H(m.lo),10),ceilDiv(data.H(m.lo)-9*d.hi,2)}),
             min(x.hi-10*d.lo,data.H(m.hi))};
    {
      Model model(51,m,d,x,f,100,data.rootAvoid,data.cs,9);
      cells++;
      const int mid=(m.lo+m.hi)/2;
      bool ok=check(model,mid,d,x);
      for(int j=m.lo;ok && j<=m.hi;j++) if (j!=mid)ok=check(model,j,d,x);
      if(ok)return true;
    }
    if(m.lo==m.hi && d.lo==d.hi && x.lo==x.hi) {
      Model exactModel(51,m,d,x,f,100,data.rootAvoid,data.cs,9);
      auto achieved=exactModel.shortAvoidance(m.lo,d,x,true).lo
        -charge(data.rr,exactModel,m.lo,d,x)-charge(reverse,exactModel,m.lo,d,x);
      cerr<<"available "<<achieved<<" required "<<goal<<'\n';
      cerr<<"uncovered "<<m.lo<<' '<<d.lo<<' '<<x.lo<<'\n';return false;
    }
    Int sm=(m.hi-m.lo)*100, sd=(d.hi-d.lo)*6,sx=x.hi-x.lo;
    if(sm>=max(sd,sx)){Int k=(m.lo+m.hi)/2;return cover({m.lo,k},d,x)&&cover({k+1,m.hi},d,x);}
    if(sd>=sx){Int k=(d.lo+d.hi)/2;return cover(m,{d.lo,k},x)&&cover(m,{k+1,d.hi},x);}
    Int k=(x.lo+x.hi)/2;return cover(m,d,{x.lo,k})&&cover(m,d,{k+1,x.hi});
  }
};

int main(int argc,char **argv) {
  if(argc!=10)throw logic_error("expected mode, reserve, m, D, X intervals and target");
  string mode=argv[1];int r=stoi(argv[2]);
  Range m={stoi(argv[3]),stoi(argv[4])},d={stoi(argv[5]),stoi(argv[6])},x={stoi(argv[7]),stoi(argv[8])};
  Int target=stoll(argv[9]);
  if(mode=="caps"){
    auto H=[](Int i) {return 114*i-22*1275;};
    Range f={max({Int(0),x.lo-10*d.hi,ceilDiv(H(m.lo),10),ceilDiv(H(m.lo)-9*d.hi,2)}),
             min(x.hi-10*d.lo,H(m.hi))};
    if(f.lo>f.hi)throw logic_error("empty regional box");
    Model model(51,m,d,x,f,48,readTables(51,r),census(51),r);
    for(int q=r;q<=51;q+=3)cout<<q<<' '<<regionalCap(model,q,r)<<'\n';
  }else if(mode=="p9" && r==9){
    Verification data(51,100,target,1);
    RootBox proof{data,{},target};data.readRules("reverse-bounds.txt",proof.reverse);
    if(!proof.cover(m,d,x))return 1;
    cout<<proof.worst<<' '<<proof.cells<<' '<<proof.tests<<'\n';
  }else throw logic_error("invalid numerical mode");
}
