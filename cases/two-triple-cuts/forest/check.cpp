#include "forest_bounds.hpp"

constexpr Int bankUnit = 1000000000000000000LL;
// A verified rule bounds all long components for a stated interval of m.
// The first eight coefficients give the baseline and the six nonnegative
// costs. The last eight lower-bound the first moment of raw marked sixes.
struct Rule {
  int lo, hi;
  array<Int, 16> p{};
  vector<RootLine> credits;
  void prepare(const Census &cs) {
    map<pair<int, int>, Int> minima;
    for (auto r : cs.types) {
      Int value = 0;
      for (int i = 0; i < 8; i++)
        value += r[i] * p[8 + i];
      pair<int, int> key{r[8], r[3]};
      if (!minima.count(key))
        minima[key] = value;
      else
        minima[key] = min(minima[key], value);
    }
    credits = rootLines(minima);
  }
  Int longUpper(const Model &model, Int m, Range d, Range x) const {
    int n = model.n, k = model.k;
    Int H = model.H(m), L = model.L;
    Int N2 = m * (m + 8) - ceilDiv(9 * m * m, n);
    auto v = model.reg[n - 6].v;
    Int vd = (n - 1) * choose2(k - 1), pd = choose2(k - 1) + (n - 3) * (k - 2),
        hr = m * (L - 3 * vd + 3 * pd) - H;
    Int jh = min((L - d.lo) * v.hi, hr - d.lo * v.lo);
    auto raw = model.reg[n - 6].raw;
    Int jj = min((L - d.lo) * raw.hi,
                 model.rawPairs(m, d).hi - 2 * d.lo * raw.lo + d.hi * d.hi);
    Int w0 = min(model.cycleBound(0, m, d).hi,
                 model.maxW(n, m, {10 * L - x.hi, 10 * L - x.lo}));
    Wide first = max(Int(0), rootedLower(credits, n, m, d));
    first += Wide(n) * choose3(k) * p[8 + 3];
    // The same lost weight is F10 = X-10D in every occurrence.
    Wide nuisanceA = Wide(p[3]) * x.hi +
                     Wide(p[2] - 10 * p[3]) * (p[2] >= 10 * p[3] ? d.hi : d.lo);
    Wide nuisanceB = Wide(p[2]) * d.hi + Wide(p[3]) * min(H, x.hi - 10 * d.lo);
    Wide bound = Wide(p[0]) + Wide(p[1]) * m + min(nuisanceA, nuisanceB) +
                 Wide(p[4]) * N2 + Wide(p[5]) * jh + Wide(p[6]) * jj +
                 Wide(p[7]) * w0 - first;
    return ceilDiv(bound, bankUnit / unit);
  }
};
struct Verification {
  int n, bins, divisor;
  bool useEdgeTypes = false, includeSecondFailure = false;
  Int w, L, goal;
  vector<Rule> rr, reverse;
  Int markedRootCap = 0;
  int mixNum = 0, mixDen = 1;
  Census cs;
  vector<vector<Range>> rootAvoid;
  Int cells = 0, roots = 0, tested = 0, worst = unit, shortWorst = unit;
  Verification(int nn, int bins, Int g, int d)
      : n(nn), bins(bins), divisor(d), w(choose2(n)), L(n * choose3(n / 2)), goal(g),
        cs(census(n)), rootAvoid(readTables(n)) {
    readRules("long-bounds.txt", rr);
  }
  void readRules(const string &name, vector<Rule> &target) {
    ifstream input(name);
    Rule r;
    while (input >> r.lo >> r.hi) {
      for (auto &v : r.p)
        if (!(input >> v)) throw logic_error("bank row");
      r.prepare(cs);
      target.push_back(r);
    }
    if (target.empty()) throw logic_error("missing rules: " + name);
  }
  Int H(Int m) const { return m * (n - 6 + 3 * (n / 2 - 2)) - w * (n / 2 - 3); }
  Int dcap(Int m) const { return ((n - 9) / 6) * w + min(w, 3 * (w - m) / 2); }
  // D is the number of discarded labels. X = 10D + 10F. These
  // restrictions discard only empty intersections with the feasible region.
  bool clip(Range m, Range &d, Range &x) const {
    Int hl = H(m.lo), hh = H(m.hi);
    d.hi = min({d.hi, dcap(m.lo), floorDiv(x.hi - ceilDiv(hl, 10), 10),
                floorDiv(2 * x.hi - hl, 11)});
    d.lo = max({Int(0), d.lo, ceilDiv(x.lo - hh, 10)});
    if (d.lo > d.hi)
      return false;
    x.lo =
        max(x.lo, 10 * d.lo + max(ceilDiv(hl, 10), ceilDiv(hl - 9 * d.lo, 2)));
    x.hi = min(x.hi, 10 * d.hi + hh);
    return x.lo <= x.hi;
  }
  Int margin(Model &model, Int m, Range d, Range x) {
    roots++;
    Int p = model.shortAvoidance(m, d, x, useEdgeTypes).lo;
    if (mixNum) {
      auto bound = [&](const vector<Rule> &rules) {
        Int least = numeric_limits<Int>::max();
        bool found = false;
        for (const auto &r : rules) if (r.lo <= m && m <= r.hi) {
          least = min(least, r.longUpper(model, m, d, x));
          found = true;
        }
        if (!found) throw logic_error("incomplete hub price interval");
        return least;
      };
      Int value = p - bound(rr) - bound(reverse)
                  - ceilDiv(Wide(m)*markedRootCap*mixNum, choose3(n)*mixDen);
      if (value >= goal) worst = min(worst, value);
      return value;
    }
    Int value = -unit;
    for (size_t i = 0; i < rr.size(); i++)
      if (rr[i].lo <= m && m <= rr[i].hi) {
        Int bound = p - ceilDiv(rr[i].longUpper(model, m, d, x), divisor);
        if (includeSecondFailure) bound += floorDiv(p, 2);
        if (bound > value) {
          value = bound;
        }
      }
    const Int shortGoal = n == 39 ? 4 : n == 45 ? 5 : n == 51 ? 7 : 0;
    if (p < shortGoal * (unit / 100))
      return -unit;
    if (value >= goal) {
      shortWorst = min(shortWorst, p);
      worst = min(worst, value);
    }
    return value;
  }
  // With cached exterior bounds, subdivide the root parameters. A failed
  // exact test asks cover() to tighten the exterior table on a smaller box.
  bool checkRoot(Model &model, Int m, Range d, Range x) {
    if (!clip({m, m}, d, x))
      return true;
    if (margin(model, m, d, x) >= goal) {
      tested++;
      return true;
    }
    Int a = (d.lo + d.hi) / 2;
    Range midD = {a, a}, midX = x;
    if (clip({m, m}, midD, midX)) {
      Int b = (midX.lo + midX.hi) / 2;
      if (margin(model, m, midD, {b, b}) < goal)
        return false;
    }
    if (x.lo == x.hi && d.lo == d.hi)
      return false;
    if ((d.hi - d.lo) * 12 > x.hi - x.lo && d.lo < d.hi)
      return checkRoot(model, m, {d.lo, a}, x) &&
             checkRoot(model, m, {a + 1, d.hi}, x);
    Int b = (x.lo + x.hi) / 2;
    return checkRoot(model, m, d, {x.lo, b}) &&
           checkRoot(model, m, d, {b + 1, x.hi});
  }
  bool cover(Range m, Range d, Range x, int depth = 0) {
    if (!clip(m, d, x))
      return true;
    Range f = {max({Int(0), x.lo - 10 * d.hi, ceilDiv(H(m.lo), 10),
                    ceilDiv(H(m.lo) - 9 * d.hi, 2)}),
               min(x.hi - 10 * d.lo, H(m.hi))};
    cells++;
    // Release cached surfaces before recursing.
    {
      Model model(n, m, d, x, f, bins, rootAvoid, cs, mixNum ? 6 : 0, mixNum, mixDen);
      Int mid = (m.lo + m.hi) / 2;
      bool ok = checkRoot(model, mid, d, x);
      for (Int j = m.lo; ok && j <= m.hi; j++)
        if (j != mid)
          ok = checkRoot(model, j, d, x);
      if (ok)
        return true;
    }
    if (m.lo == m.hi && d.lo == d.hi && x.lo == x.hi) {
      cerr << "uncovered " << m.lo << ' ' << d.lo << ' ' << x.lo << " depth "
           << depth << '\n';
      return false;
    }
    Int sm = (m.hi - m.lo) * 100, sd = (d.hi - d.lo) * 6, sx = x.hi - x.lo;
    if (sm >= max(sd, sx)) {
      Int b = (m.lo + m.hi) / 2;
      return cover({m.lo, b}, d, x, depth + 1) &&
             cover({b + 1, m.hi}, d, x, depth + 1);
    }
    if (sd >= sx) {
      Int b = (d.lo + d.hi) / 2;
      return cover(m, {d.lo, b}, x, depth + 1) &&
             cover(m, {b + 1, d.hi}, x, depth + 1);
    }
    Int b = (x.lo + x.hi) / 2;
    return cover(m, d, {x.lo, b}, depth + 1) &&
           cover(m, d, {b + 1, x.hi}, depth + 1);
  }
};
#ifndef WILD_NUMBER_FOREST_LIBRARY
int main(int argc, char **argv) {
  if (argc == 6 && string(argv[1]) == "--hub-ratio") {
    int lo = stoi(argv[2]), hi = stoi(argv[3]), numerator = stoi(argv[4]), denominator = stoi(argv[5]);
    if (lo < 425 || hi > 1275 || lo > hi || numerator <= 0 || numerator >= denominator)
      throw logic_error("invalid hub-ratio parameters");
    Verification test(51, 48, 1, 1);
    test.mixNum = numerator; test.mixDen = denominator; test.useEdgeTypes = true;
    test.readRules("reverse-bounds.txt", test.reverse);
    // A uniform cap on the remaining 14 blocks being short-free, conditional
    // on the uniformly singled-out fifteenth ordinary triple belonging to H.
    int q = 48; Int W = test.dcap(lo), H = test.H(hi);
    Model base(51, {lo,hi}, {0,W}, {0,10*W+H}, {0,H}, 64, test.rootAvoid, test.cs, 6);
    Int wedgeMass = base.normalized({0, base.maxW(q, base.reg[q].v.lo, base.reg[q].b)}, q, 3).hi;
    Int wedgePrice = prod({0,ceilDiv(wedgeMass,2)}, base.disjointSum(q-9,0,0).p).hi;
    test.markedRootCap = min(base.disjointSum(q,0,0).p.hi, base.disjointSum(q,2,0).p.hi + wedgePrice);
    if (!test.cover({lo,hi},{0,W},{0,10*W+H})) return 1;
    cout << "hub ratio " << numerator << '/' << denominator << " on " << lo << ".." << hi
         << " cells " << test.cells << " root tests " << test.roots << " margin " << test.worst << "/1e12\n";
    return 0;
  }
  int n = 57, divisor = 1;
  if (argc == 2 || (4 <= argc && argc <= 6)) {
    n = stoi(argv[1]);
    if (n == 39) divisor = 5;
    else if (n == 45) divisor = 3;
    else if (n == 51) divisor = 2;
    else if (n != 57) throw logic_error("unsupported order");
  } else if (argc != 1) throw logic_error("supply one graph order");
  int lo = (choose2(n) + 2) / 3;
  int hi = choose2(n), bins = n == 57 ? 24 : 14;
  Int goal = n == 57 ? unit / 100000 : unit / 1000;
  if (argc >= 4) {
    if (n != 51) throw logic_error("K51 option supplied for another order");
    int value = stoi(argv[3]);
    if (string(argv[2]) == "--winning-through") {
      if (argc != 4 || value < lo || value > hi) throw logic_error("invalid rooted triple limit");
      hi = value;
      divisor = 1;
      bins = 96;
      goal = unit / 1000000;
    } else if (string(argv[2]) == "--paired-band" && argc == 6) {
      int start = stoi(argv[4]), stop = stoi(argv[5]);
      if (start < lo || stop > hi || start > stop || value < 1 || value > 1000000)
        throw logic_error("invalid two-failure band");
      lo = start;
      hi = stop;
      bins = 160;
      goal = value * (unit / 1000000);
    } else if (string(argv[2]) == "--near-margin" && argc <= 5) {
      if (value < 1 || value > 1000000) throw logic_error("invalid millionths");
      bins = 48;
      if (argc == 5) {
        int stop = stoi(argv[4]);
        if (stop < lo || stop > hi) throw logic_error("invalid near-layout range");
        hi = stop;
        bins = 96;
      }
      goal = value * (unit / 1000000);
    } else {
      throw logic_error("unknown forest option");
    }
  }
  Verification T(n, bins, goal, divisor);
  T.useEdgeTypes = (argc >= 4);
  T.includeSecondFailure = argc == 6;
  set<pair<int, int>> ranges;
  for (auto &r : T.rr)
    if (r.hi >= lo && r.lo <= hi)
      ranges.insert({max(lo, r.lo), min(hi, r.hi)});
  int last = lo - 1;
  for (auto [a, b] : ranges) {
    if (a != last + 1)
      throw logic_error("missing parameter range");
    last = b;
    Int d = T.dcap(a);
    if (!T.cover({a, b}, {0, d}, {0, 10 * d + T.H(b)}))
      return 1;
    cout << "certified " << a << ' ' << b << " models " << T.cells
         << " root boxes " << T.tested << " root tests " << T.roots << " lower "
         << T.worst << " short-free " << T.shortWorst << " in units 1e-12\n"
         << flush;
  }
  if (last != hi)
    throw logic_error("missing last range");
}

#endif
