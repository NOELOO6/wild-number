#pragma once
// Integer enclosures for the forest sieve described in ../forest-sieve.md.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using Int = int64_t;
using Wide = __int128_t;
constexpr Int unit = 1000000000000LL;
Int floorDiv(Wide a, Wide d) {
  if (d <= 0)
    throw logic_error("denominator");
  return a >= 0 ? Int(a / d) : -Int((-a + d - 1) / d);
}
Int ceilDiv(Wide a, Wide d) { return -floorDiv(-a, d); }
Int choose2(Int n) { return n < 2 ? 0 : n * (n - 1) / 2; }
Int choose3(Int n) { return n < 3 ? 0 : n * (n - 1) * (n - 2) / 6; }
struct Range {
  Int lo = 0, hi = 0;
};
Range prod(Range a, Range b) {
  array<Wide, 4> v = {Wide(a.lo) * b.lo, Wide(a.lo) * b.hi, Wide(a.hi) * b.lo,
                      Wide(a.hi) * b.hi};
  return {floorDiv(*min_element(v.begin(), v.end()), unit),
          ceilDiv(*max_element(v.begin(), v.end()), unit)};
}
// Probability bounds use units of 10^-12. The second local coordinate
// counts good subdivisions of six-sets, ten per unspoiled six-set.
struct Point {
  Int v;
  Range b, p;
};
struct Plane {
  Int a, x, y;
};
struct Envelope {
  Range p;
  vector<Plane> lo, hi;
};
Envelope envelope(const vector<Point> &pts) {
  if (pts.empty())
    throw logic_error("empty local table");
  Envelope out{
      {numeric_limits<Int>::max(), numeric_limits<Int>::min()}, {}, {}};
  // Regression chooses slopes only. Every intercept is subsequently checked at
  // both ends of every integer cell, so the bounds do not depend on regression
  // accuracy.
  long double sx = 0, sy = 0, xx = 0, yy = 0, xy = 0;
  int len = pts.size();
  for (auto p : pts) {
    long double x = p.v, y = (p.b.lo + p.b.hi) * .5L;
    sx += x;
    sy += y;
    xx += x * x;
    yy += y * y;
    xy += x * y;
    out.p.lo = min(out.p.lo, p.p.lo);
    out.p.hi = max(out.p.hi, p.p.hi);
  }
  sx /= len;
  sy /= len;
  xx = max(0.L, xx / len - sx * sx);
  yy = max(0.L, yy / len - sy * sy);
  xy = xy / len - sx * sy;
  for (int upper = 0; upper <= 1; upper++) {
    long double v0 = 0, vx = 0, vy = 0;
    for (auto p : pts) {
      long double v = upper ? p.p.hi : p.p.lo;
      v0 += v;
      vx += v * p.v;
      vy += v * (p.b.lo + p.b.hi) * .5L;
    }
    vx = vx / len - sx * v0 / len;
    vy = vy / len - sy * v0 / len;
    long double ax = xx > 1e-12L ? vx / xx : 0, ay = yy > 1e-12L ? vy / yy : 0,
                det = xx * yy - xy * xy;
    long double bx = det > 1.e-9L * max(1.L, xx * yy)
                         ? (yy * vx - xy * vy) / det
                         : ax,
                by = det > 1.e-9L * max(1.L, xx * yy)
                         ? (xx * vy - xy * vx) / det
                         : ay;
    for (auto [xf, yf] :
         {pair{ax, 0.L}, pair{0.L, ay}, pair{bx, by},
          pair{bx * .75L, by * .75L}, pair{1.25L * bx, 1.25L * by}}) {
      Int x = min(Int(0), Int(llroundl(xf))),
          y = min(Int(0), Int(llroundl(yf))),
          a = upper ? numeric_limits<Int>::min() : numeric_limits<Int>::max();
      for (auto p : pts) {
        Int z =
            (upper ? p.p.hi : p.p.lo) - x * p.v - y * (upper ? p.b.hi : p.b.lo);
        a = upper ? max(z, a) : min(z, a);
      }
      (upper ? out.hi : out.lo).push_back({a, x, y});
    }
  }
  return out;
}
// v counts distinct root triples, raw counts labeled ordinary six-sets,
// minJ is a lower bound for distinct ordinary six-sets, and b counts their good
// subdivisions.
struct Region {
  Range v, raw;
  Int minJ;
  Range b;
};
#ifdef WILD_NUMBER_GROUPED_REGIONS
#include "grouped_region_bounds.hpp"
#endif
struct RootLine {
  Int base, change, cycle;
};
struct Census {
  set<array<int, 9>> types;
  array<vector<RootLine>, 4> planes;
};
// Any slope gives a lower plane in the number of ordinary shared six-sets.
// The two possible root-square flags supply its two intercepts.
vector<RootLine> rootLines(const map<pair<int, int>, Int> &minima) {
  set<Int> slopes = {0};
  for (auto [a, u] : minima)
    for (auto [b, v] : minima)
      if (a.second > b.second) {
        Int s = floorDiv(Wide(u) - v, a.second - b.second);
        slopes.insert(s);
        slopes.insert(s + 1);
      }
  vector<RootLine> ans;
  for (auto s : slopes) {
    Int l[2] = {INT64_MAX, INT64_MAX};
    for (auto [key, y] : minima)
      l[key.first] = min(l[key.first], y - s * key.second);
    ans.push_back({l[0], l[1] - l[0], s});
  }
  return ans;
}
Int rootedLower(const vector<RootLine> &lines, int n, Int m, Range dup) {
  Int pop = n * (n - 1), w = choose2(n), lo = 2 * (w - m),
      hi = min(pop, 3 * (w - m));
  Int res = INT64_MIN;
  for (auto p : lines)
    res = max(res, pop * p.base + p.change * (p.change < 0 ? hi : lo) +
                       p.cycle * (p.cycle < 0 ? 5 * dup.hi : 2 * dup.lo));
  return res;
}
struct LocalPrice {
  Int sign, den, a, b;
};
using RegionPrices = map<pair<int, int>, vector<LocalPrice>>;
RegionPrices readPrices(int n) {
  RegionPrices result;
  ifstream in("region-prices.txt");
  Int q, s, sgn, den, y0, y1, y2, y3, y4;
  if (!in)
    throw runtime_error("missing regional prices");
  while (in >> q >> s >> sgn >> den >> y0 >> y1 >> y2 >> y3 >> y4) {
    if (abs(sgn) != 1 || den <= 0)
      throw logic_error("invalid regional price");
    Int r = q - s;
    for (Int i = 0; i <= s / 2; i++)
      for (Int a = 0; a <= r / 2; a++)
        for (Int b = 0; b <= min(s - 2 * i, r - 2 * a); b++) {
          if (q - 2 * (a + b + i) > n + 1 - q)
            continue;
          if (Wide(y0) + i * y1 + b * y2 + a * y3 + choose3(i + b + a) * y4 >
              Wide(sgn) * choose3(a) * den)
            throw logic_error("failed regional price");
        }
    result[{q, s}].push_back(
        {sgn, den, n * y0 + choose2(s) * y1 + s * r * y2 + choose2(r) * y3,
         y4});
  }
  return result;
}
struct Model {
  int n, k, t, bins;
  int reserved, mixedNum, mixedDen;
  // Count only the ordinary triples outside the hub. A term supported on v
  // vertices of the obstruction graph survives removal of one ordinary block
  // with probability 1-v/t.
  Range rootTerm(int q, Range value) const {
    if (!mixedNum) return value;
    Int den = t * mixedDen, num = t * (mixedDen-mixedNum) + (n-q)/3 * mixedNum;
    return {floorDiv(Wide(num)*value.lo, den), ceilDiv(Wide(num)*value.hi, den)};
  }
  Int L, w;
  Range dup, loss;
  vector<Region> reg;
#ifdef WILD_NUMBER_GROUPED_REGIONS
  vector<vector<Range>> subdivisionsByCount;
#endif
  vector<vector<Range>> rootAvoid;
  Census census;
  map<tuple<int, int, int>, Envelope> saved;
  Model(int nn, Range m, Range d, Range x, Range f, int bins,
        const vector<vector<Range>> &tables, const Census &c,
        int reserve = 0, int numerator = 0, int denominator = 1)
      : n(nn), k(n / 2), t((n-reserve) / 3), bins(bins),
        reserved(reserve), mixedNum(numerator), mixedDen(denominator), L(n * choose3(k)), w(choose2(n)),
        dup(d), loss(x), rootAvoid(tables), census(c) {
    for (int q = 0; q <= n; q++) {
#ifdef WILD_NUMBER_GROUPED_REGIONS
      auto local=groupedRegion(n,q,m,d,x,f);
      reg.push_back(local.bounds);
      subdivisionsByCount.push_back(std::move(local.subdivisionsByCount));
#else
      Int z = n - q,
          bl = max({Int(0), w - 3 * k * z + 2 * choose2(z),
                    q * max(Int(0), Int(q - (n + 1) / 2))}),
          bh = min({w, choose2(q), w - 3 * k * z + 3 * choose2(z)});
      Range v = {max({Int(0), ceilDiv(bl, 3), bl - w + m.lo, m.lo - z * 3 * k}),
                 min({choose3(q), bh, m.hi - ceilDiv(w - bh, 3)})};
      Int ne = choose2(q), a = ne / n, r = ne % n, lb = max(0, q - (n + 1) / 2),
          ub = q / 2;
      Int h = ub > lb ? (ne - n * lb) / (ub - lb) : 0,
          s = ub > lb ? (ne - n * lb) % (ub - lb) : 0;
      Range raw = {n * choose3(a) + r * choose2(a),
                   n * choose3(lb) + h * (choose3(ub) - choose3(lb)) +
                       choose3(lb + s) - choose3(lb)};
      Int minJ = max({ceilDiv(raw.lo, 5), raw.lo - d.hi, Int(0)});
      Range b = {
          max({Int(0), 10 * ceilDiv(raw.lo, 5) - f.hi, 10 * raw.lo - x.hi}),
          min(10 * L - x.lo, 10 * raw.hi)};
      reg.push_back({v, raw, minJ, b});
#endif
    }
  }
  Range subdivisionRange(int q, Int v) const {
#ifdef WILD_NUMBER_GROUPED_REGIONS
    return subdivisionsByCount[q][v];
#else
    const auto &z = reg[q];
    return {max(z.b.lo, 10*z.minJ-v*(n-3+3*max(0,(q-4)/2))), z.b.hi};
#endif
  }
  Int deg(int q) const {
    return max(Int(0), min(choose3(q - 3),
                           Int(min(n - 6, q - 3) + 3 * max(0, (q - 4) / 2))));
  }
  Range afterRaw(int q, int s, Range b) const {
    static const RegionPrices prices = readPrices(n);
    Range out = reg[q - s].raw;
    auto prop = prices.find({q, s});
    if (prop == prices.end())
      return out;
    Range raw = {max(reg[q].raw.lo, ceilDiv(b.lo, 10)),
                 min(reg[q].raw.hi, floorDiv(b.hi + loss.hi, 10))};
    for (auto p : prop->second) {
      Int low =
          ceilDiv(Wide(p.a) + Wide(p.b) * (p.b >= 0 ? raw.lo : raw.hi), p.den);
      if (p.sign == 1)
        out.lo = max(out.lo, low);
      else
        out.hi = min(out.hi, -low);
    }
    return out;
  }
  Int H(Int m) const { return m * (n - 6 + 3 * (k - 2)) - w * (k - 3); }
  Range cycleBound(int mode, Int m, Range d) const {
    return {rootedLower(census.planes[mode], n, m, d),
            -rootedLower(census.planes[mode + 1], n, m, d)};
  }
  Range rawPairs(Int m, Range d) const {
    auto x = cycleBound(2, m, d);
    Int self = L * choose3(k - 3);
    return {x.lo + self, x.hi + self};
  }
  // Sum (good subdivisions of S) * (root triples outside S).
  Range rootTripleIncidence(int q, Int v, Range b) const {
    auto Q = reg[q], a = reg[q - 3], c = reg[q - 6];
    Int missLo = max(Int(0), 10 * Q.raw.lo - b.hi),
        missHi = min(loss.hi, 10 * Q.raw.hi - b.lo);
    auto rr = afterRaw(q, 3, b);
    Int lo = max({v * a.b.lo, b.lo * c.v.lo, 10 * v * rr.lo - missHi * c.v.hi});
    Int hi = min({v * a.b.hi, b.hi * c.v.hi, 10 * v * rr.hi - missLo * c.v.lo});
    if (q == n) {
      Int vd = (n - 1) * choose2(k - 1),
          pd = choose2(k - 1) + (n - 3) * (k - 2);
      Int raw = v * (L - 3 * vd + 3 * pd) - H(v);
      lo = max(lo, 10 * raw - missHi * c.v.hi);
      hi = min(hi, 10 * raw - missLo * c.v.lo);
    }
    return {lo, hi};
  }
  // Ordered pairs of disjoint six-sets, weighted by their good subdivisions.
  Range disjointSixIncidence(int q, Int v, Range b) const {
    auto Q = reg[q], a = reg[q - 6];
    Int missLo = max(Int(0), 10 * Q.raw.lo - b.hi),
        missHi = min(loss.hi, 10 * Q.raw.hi - b.lo);
    auto rr = afterRaw(q, 6, b);
    Int lo = max({Int(0), b.lo * a.b.lo, 10 * b.lo * rr.lo - missHi * a.b.hi,
                  100 * Q.raw.lo * a.raw.lo - 20 * missHi * a.raw.hi});
    Int hi = min(
        {b.hi * a.b.hi, 10 * b.hi * rr.hi - missLo * a.b.lo,
         100 * Q.raw.hi * a.raw.hi - 20 * missLo * a.raw.lo + missHi * missHi});
    if (q == n) {
      auto p = rawPairs(v, dup);
      lo = max(lo, 100 * p.lo - 20 * missHi * a.raw.hi);
      hi = min(hi, 100 * p.hi - 20 * missLo * a.raw.lo + missHi * missHi);
    }
    return {lo, hi};
  }
  Range weightedSum(const Envelope &child, int q, Int v, Range b,
                    Int denfac) const {
    auto vh = rootTripleIncidence(q, v, b), ee = disjointSixIncidence(q, v, b);
    Int lo = child.p.lo, hi = child.p.hi;
    Wide L0 = Wide(lo) * (lo < 0 ? b.hi : b.lo),
         U0 = Wide(hi) * (hi < 0 ? b.lo : b.hi);
    for (auto g : child.lo)
      L0 = max(L0, Wide(g.a) * (g.a < 0 ? b.hi : b.lo) + Wide(g.x) * vh.hi +
                       Wide(g.y) * ee.hi);
    for (auto g : child.hi)
      U0 = min(U0, Wide(g.a) * (g.a < 0 ? b.lo : b.hi) + Wide(g.x) * vh.lo +
                       Wide(g.y) * ee.lo);
    Int den = denfac * choose3(q) * choose3(q - 3), num = ((q-reserved) / 3) * ((q-reserved) / 3 - 1);
    return {floorDiv(L0 * num, den), ceilDiv(U0 * num, den)};
  }
  // Alternating sums for disjoint marked edges. The insertion factor is
  // p_2 / (i+1) when i of those edges have already been selected.
  const Envelope &disjointSum(int q, int d, int i) {
    auto key = make_tuple(q, d, i);
    auto f = saved.find(key);
    if (f != saved.end())
      return f->second;
    auto z = reg[q];
    vector<Point> pts;
    const Envelope *child = d > i ? &disjointSum(q - 6, d, i + 1) : nullptr;
    for (Int v = z.v.lo; v <= z.v.hi; v++) {
      if (v < 0 || v >= Int(rootAvoid[q].size()) ||
          rootAvoid[q][v].lo > rootAvoid[q][v].hi)
        continue;
      auto range = subdivisionRange(q,v);
      Int bot=range.lo, top=range.hi;
      if (bot > top)
        continue;
      int count = child && bot < top ? min(Int(bins), top - bot + 1) : 1;
      for (int b = 0; b < count; b++) {
        Range e = {bot + (top - bot + 1) * b / count,
                   bot + (top - bot + 1) * (b + 1) / count - 1},
              p = rootTerm(q, rootAvoid[q][v]);
        if (child) {
          auto w0 = weightedSum(*child, q, v, e, i + 1);
          p = {p.lo - w0.hi, p.hi - w0.lo};
        }
        pts.push_back({v, e, p});
      }
    }
    return saved.emplace(key, envelope(pts)).first->second;
  }
  Int maxW(int q, Int v, Range e) const {
    Int K = max(0, (q - 4) / 2), g = deg(q);
    return min({(choose3(q) - v) * (g * (g - 1) - 3 * K * (K - 1)),
                2 * e.hi * (g - 1), 2 * e.hi * choose3(q - 6)});
  }
  // Ordered wedges of three pairwise disjoint clean triple blocks.
  Range rootWedges(Int m, Range b, Range d, Range x) const {
    auto raw = cycleBound(0, m, d);
    Int g = deg(n), a = g - (k - 3), c = g - 3 * (k - 3),
        central = ceilDiv((3 * m - w) * a * (a - 1) + (w - m) * c * (c - 1), 2);
    Int lost = 2 * (g - 1) * max(Int(0), 2 * x.hi - H(m));
    return {max(Int(0), raw.lo - central - lost - 40 * d.hi * g),
            min(raw.hi, maxW(n, m, b))};
  }
  Range normalized(Range x, int q, int s) const {
    Wide num = unit, den = 1;
    for (int h = 0; h < s; h++) {
      num *= (q-reserved) / 3 - h;
      den *= choose3(q - 3 * h);
    }
    return {floorDiv(num * x.lo, den), ceilDiv(num * x.hi, den)};
  }
  Range shortAvoidance(Int m, Range d, Range x, bool splitEdgeTypes = false) {
    // Root constraints may be narrowed while the cached exterior surfaces
    // remain valid.
    auto original = loss, originalD = dup;
    loss = x;
    dup = d;
    Range b = {10 * L - x.hi, 10 * L - x.lo};
    auto W0 = rootWedges(m, b, d, x), w3 = normalized(W0, n, 3);
    Range trees[7] = {{}, {}, {}, {floorDiv(w3.lo, 3), ceilDiv(w3.hi, 2)}};
    Int lowEdges = 0;
    if (splitEdgeTypes) {
      // A low edge has only matching labels transversal to both triples.
      const Int lowDegree = n - 6;
      lowEdges = min({b.hi, 4 * L, (choose3(n) - m) * lowDegree / 2});
      const Int triangles = 3 * b.hi + (lowDegree + 35) * lowEdges / 3;
      const Int nonBroken = normalized({W0.lo - 2 * triangles, W0.lo}, n, 3).lo;
      trees[3].lo = max(trees[3].lo, floorDiv(nonBroken, 2));
    }
    Int run = w3.hi;
    int powers[] = {0, 0, 0, 0, 16, 125, 1296},
        facts[] = {0, 1, 2, 6, 24, 120, 720};
    for (int h = 4; h <= 6; h++) {
      run = ceilDiv(Wide(run) * deg(n - 3 * (h - 2)) * (t - h + 1),
                    choose3(n - 3 * (h - 1)));
      if (h == 4 && splitEdgeTypes) {
        // A high stem removes its whole internal-edge group from the leaf choices.
        const Int degree = deg(n - 6), group = (n - 10) / 2;
        const Int lowWedges = min(W0.hi, 2 * lowEdges * deg(n - 3));
        const Int path = W0.hi * (degree - group) + group * lowWedges;
        const Int star = W0.hi * (degree - 2 * group) + 2 * group * lowWedges;
        run = min(run, normalized({0, path}, n, 4).hi);
        trees[4] = {0, ceilDiv(normalized({0, 12 * path + 4 * star}, n, 4).hi, 24)};
      } else {
        trees[h] = {0, ceilDiv(Wide(run) * powers[h], facts[h])};
      }
    }
    Int left = mixedNum ? -unit : 0, right = unit;
    // A component on h vertices contributes h-1 forest edges. Up to
    // degree five, the only mixtures with two nontrivial trees have sizes
    // (3,3) and (3,4). All remaining components are disjoint single edges.
    for (int dp : {1, 2, 3, 4, 5}) {
      // Populate exterior recursions with the original parameter rectangle.
      loss = original;
      auto &first = disjointSum(n - 6, dp, 1);
      loss = x;
      auto v = weightedSum(first, n, m, b, 1);
      const auto root = rootTerm(n, rootAvoid[n][m]);
      Range ans = {root.lo - v.hi, root.hi - v.lo};
      loss = original;
      for (int h = 3; h <= min(6, dp + 1); h++) {
        auto a = prod(trees[h], disjointSum(n - 3 * h, dp - h + 1, 0).p);
        if (h % 2) {
          ans.lo += a.lo;
          ans.hi += a.hi;
        } else {
          ans.lo -= a.hi;
          ans.hi -= a.lo;
        }
      }
      if (dp >= 4) {
        int q = n - 9;
        auto wc = normalized({0, maxW(q, reg[q].v.lo, reg[q].b)}, q, 3);
        auto pair = prod(trees[3], {0, ceilDiv(wc.hi, 4)});
        auto a = prod(pair, disjointSum(n - 18, dp - 4, 0).p);
        ans.lo += a.lo;
        ans.hi += a.hi;
        if (dp == 5) {
          Int y = ceilDiv(Wide(wc.hi) * deg(q - 6) * ((q-reserved) / 3 - 3) * 2,
                          3 * choose3(q - 9));
          auto p = prod(prod(trees[3], {0, y}), disjointSum(n - 21, 0, 0).p);
          ans.lo -= p.hi;
        }
      }
      if (dp % 2)
        left = max(left, ans.lo);
      else
        right = min(right, ans.hi);
    }
    loss = original;
    dup = originalD;
    return {left, right};
  }
};
void collect(Census &c, int n, int rootlen, const vector<int> &type) {
  int sz = (n + 1) / 2;
  vector<vector<int>> adj(sz, vector<int>(sz));
  int start = 0;
  for (int l : type) {
    for (int j = 0; j < l; j++) {
      int a = start + j, b = start + (j + 1) % l;
      adj[a][b]++;
      adj[b][a]++;
    }
    start += l;
  }
  array<int, 9> row = {};
  row[8] = rootlen == 2;
  for (int a = 1; a < sz; a++)
    for (int b = a + 1; b < sz; b++)
      for (int d = b + 1; d < sz; d++) {
        int i = adj[a][b] + adj[a][d] + adj[b][d], u = a == 1;
        row[u * 4 + i]++;
      }
  c.types.insert(row);
}
void extend(Census &c, int n, int remain, int first, vector<int> &v) {
  if (!remain) {
    collect(c, n, v.front(), v);
    return;
  }
  for (int i = first; i <= remain; i++) {
    v.push_back(i);
    extend(c, n, remain - i, i, v);
    v.pop_back();
  }
}
Census census(int n) {
  Census c = {};
  for (int i = 2; i <= (n + 1) / 2; i++) {
    vector<int> v = {i};
    extend(c, n, (n + 1) / 2 - i, 2, v);
  }
  array<map<pair<int, int>, Int>, 4> minima;
  for (auto row : c.types) {
    Int ww = 0, jj = 0;
    for (int u = 0; u <= 1; u++)
      for (int i = 0; i <= 3; i++) {
        int z = 6 - 2 * i - u, rest = n / 2 - i - z;
        ww += row[4 * u + i] * (choose3(z) + i * max(0, z) * rest);
        jj += row[4 * u + i] * choose3(rest);
      }
    array<Int, 4> eval = {ww, -ww, jj, -jj};
    for (int i = 0; i < 4; i++) {
      auto key = pair{row[8], row[3]};
      auto &map = minima[i];
      if (!map.count(key))
        map[key] = eval[i];
      else
        map[key] = min(map[key], eval[i]);
    }
  }
  for (int i = 0; i < 4; i++)
    c.planes[i] = rootLines(minima[i]);
  return c;
}
vector<vector<Range>> readTables(int n, int reserve = 0) {
  vector<vector<Range>> rootAvoid(n + 1);
  rootAvoid[0] = {{unit, unit}};
  for (int q = reserve ? reserve : 3; q <= n; q += 3) {
    ifstream f("root-" + to_string(q) + ".txt");
    if (!f)
      throw runtime_error("missing rooted avoidance table");
    Int v, l, h;
    while (f >> v >> l >> h) {
      if (v != Int(rootAvoid[q].size()))
        throw logic_error("avoidance table index");
      rootAvoid[q].push_back({l * (unit / 100000000), h * (unit / 100000000)});
    }
  }
  return rootAvoid;
}
