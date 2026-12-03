#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <vector>
using namespace std;
int edges[105], edge[21], ep[128], columns[70][105], chosen[12],
    idx_global[1 << 21];
#ifdef CROSSCHECK
bool winsIndividually(int n) {
  for (int s = 0; s < 70; s++) {
    int roles[14] = {}, h = 0, j = 0;
    bool bad = false;
    for (int q = 0; q < n; q++) {
      int c = columns[s][chosen[q]];
      if (c == 14) {
        bad = true;
        break;
      }
      roles[c]++;
      if (c == 4 || c == 6)
        j++;
      if (c == 9 || c == 10 || c == 12 || c == 13)
        h++;
    }
    if (bad || h + 3 * j > 6)
      continue;
    if (h + 3 * j < 4)
      return true;
    if (h + 3 * j == 5 && j == 1)
      return true;
    if (h + 3 * j == 6 && j == 2)
      return true;
    if (h + 3 * j == 4 && (n > 6 || roles[9] + roles[13] >= 2))
      return true;
  }
  return false;
}

#endif
// Costs on a single split never exceed 100. Sixteen unsigned byte lanes
// therefore compute sixteen independent integer tests without overflow.
using ByteVec = unsigned char __attribute__((vector_size(16)));
struct SplitCosts {
  ByteVec cost, j, w;
};
SplitCosts splitCosts[105][5];
void prepareSplitCosts() {
  for (int z = 0; z < 105; z++)
    for (int s = 0; s < 80; s++) {
      int x = s < 70 ? columns[s][z] : 14;
      auto &v = splitCosts[z][s / 16];
      int i = s % 16;
      bool j = x == 4 || x == 6, h = x == 9 || x == 10 || x == 12 || x == 13;
      v.cost[i] = x == 14 ? 10 : (h + 3 * j);
      v.j[i] = j;
      v.w[i] = x == 9 || x == 13;
    }
}
bool winsBySplit(int n) {
  for (int s = 0; s < 5; s++) {
    ByteVec cost{}, j{}, w{};
    for (int q = 0; q < n; q++) {
      const auto &p = splitCosts[chosen[q]][s];
      cost += p.cost;
      j += p.j;
      w += p.w;
    }
    ByteVec yes =
        (cost < 4) | ((cost == 5) & (j == 1)) | ((cost == 6) & (j == 2));
    if (n > 6)
      yes |= cost == 4;
    else
      yes |= (cost == 4) & (w >= 2);
    if (s == 4)
      for (int i = 6; i < 16; i++)
        yes[i] = 0;
    unsigned long long a[2];
    memcpy(a, &yes, 16);
    if (a[0] | a[1])
      return true;
  }
  return false;
}

// Extra profile entries come from the Lean endgame classification. The
// doubled kinds, in Score39.doubleTypes order, form eight base-five digits.
// A legal seven-set has at most three of each kind except kind 4, for
// which the nine cross edges allow four. The sentinel marks a closed cut.
#ifdef SETTLED_DUAL
// The four-vertex path plus edge base with a good dual is already settled.
// On a seven-set using all 15 colors without a triple, deleting a vertex
// with two intact doubles leaves exactly two missing colors on its spokes.
unsigned outsidePair[105];
bool pathAndEdge[105][105];
void prepareDualTest() {
  int a[105], b[105];
  for (int i = 0; i < 105; ++i) {
    int mask = edges[i];
    a[i] = edge[__builtin_ctz(mask)];
    b[i] = edge[__builtin_ctz(mask & (mask - 1))];
    outsidePair[i] = 127 ^ (a[i] | b[i]);
  }
  for (int i = 0; i < 105; ++i)
    for (int j = 0; j < 105; ++j) {
      unsigned common = (a[i] | b[i]) & (a[j] | b[j]);
      pathAndEdge[i][j] = __builtin_popcount(common) == 2 &&
          (common == unsigned(a[i]) || common == unsigned(b[i]) ||
           common == unsigned(a[j]) || common == unsigned(b[j]));
    }
}
bool fastSettledDual(int n) {
  if (n != 6)
    return false;
  unsigned ones = 0, twos = 0, fours = 0;
  for (int i = 0; i < 6; ++i) {
    unsigned mask = outsidePair[chosen[i]], carry = ones & mask;
    ones ^= mask;
    fours ^= twos & carry;
    twos ^= carry;
  }
  for (unsigned roots = twos & ~(ones | fours); roots; roots &= roots - 1) {
    unsigned root = roots & -roots;
    int first = -1;
    for (int i = 0; i < 6; ++i)
      if (outsidePair[chosen[i]] & root) {
        if (first < 0)
          first = chosen[i];
        else if (pathAndEdge[first][chosen[i]])
          return true;
      }
  }
  return false;
}
bool hasSettledDual(int n);

#endif
#ifdef FULL_PROFILES
constexpr unsigned winningProfiles[] = {
#include "winning_profiles.inc"
};
unsigned roleKey[105][70];
bool green[390625];
void initProfiles() {
  int value[15];
  fill_n(value, 15, 390625);
  int power = 1;
  for (int kind : {3, 4, 6, 7, 9, 10, 12, 13}) {
    value[kind] = power;
    power *= 5;
  }
  for (int z = 0; z < 105; z++)
    for (int s = 0; s < 70; s++)
      roleKey[z][s] = value[columns[s][z]];
  for (unsigned k : winningProfiles)
    green[k] = true;
}
bool win(int n) {
#ifdef SETTLED_DUAL
  if (hasSettledDual(n))
    return true;
#endif
  if (winsBySplit(n))
    return true;
  unsigned sums[70] = {};
  for (int q = 0; q < n; q++)
    for (int s = 0; s < 70; s++)
      sums[s] += roleKey[chosen[q]][s];
  for (unsigned k : sums)
    if (k < 390625 && green[k])
      return true;
  return false;
}
#else
bool win(int n) {
#ifdef SETTLED_DUAL
  if (hasSettledDual(n))
    return true;
#endif
  return winsBySplit(n);
}
#endif
struct Star {
  array<int, 6> v;
  bool operator<(const Star &s) const { return v < s.v; }
};
int e6[6][6];
set<Star> stars, types;
struct Change {
  array<int, 6> p;
  array<int, 15> em;
};
vector<Change> group;
vector<Star> vv;
vector<unsigned short> allowed;
int col[8][8];
bool eligible(int del) {
  int mp[8], t = 0;
  for (int z = 0; z < 8; z++)
    if (z != del)
      mp[z] = t++;
  int mask[15] = {};
  for (int i = 0; i < 8; i++)
    if (i != del)
      for (int j = i + 1; j < 8; j++)
        if (j != del)
          mask[col[i][j]] |= 1 << ep[(1 << mp[i]) | (1 << mp[j])];
  int n = 0;
  for (int m : mask) {
    int b = __builtin_popcount(m);
    if (b > 2)
      return false;
    if (b == 2)
      chosen[n++] = idx_global[m];
  }
  return win(n);
}

int mode = 0; // 0: two singles of each color, 1: one dual with two singles, 2:
              // two duals
int incident[6], dualGood = 0, shape = 0, repeated, missing, m0, m1;
// A restricted run excludes a thirteen-color six-set if its two-repeat
// shape lies outside the stated hypothesis. Ordinary runs allow all four.
unsigned admissibleShapes = 15;
struct RepeatedEdge {
  unsigned first, second;
};
template <typename Read>
int sixShape(Read read) {
  unsigned first[15] = {};
  RepeatedEdge repeat[2];
  int count = 0;
  for (int i = 0; i < 6; ++i)
    for (int j = i + 1; j < 6; ++j) {
      int c = read(i, j);
      unsigned e = (1U << i) | (1U << j);
      if (first[c] == 64 || (first[c] && count == 2))
        return -1;
      if (first[c]) {
        repeat[count++] = {first[c], e};
        first[c] = 64;
      } else
        first[c] = e;
    }
  if (count < 2)
    return 4;
  unsigned support = (repeat[0].first | repeat[0].second) &
                     (repeat[1].first | repeat[1].second);
  if (__builtin_popcount(support) == 4)
    return 0;
  if (__builtin_popcount(support) == 3)
    return 1;
  for (const auto &r : repeat)
    if (support == r.first || support == r.second)
      return 2;
  return 3;
}
#ifdef SETTLED_DUAL
bool hasSettledDual(int n) {
  bool hit = fastSettledDual(n);
#ifdef CROSSCHECK
  static unsigned checks = 0;
  if (n == 6 && (++checks & 1023) == 0) {
    // Reconstruct the actual palette and classify each six-point deletion.
    int palette[21];
    fill_n(palette, 21, -1);
    for (int c = 0; c < 6; ++c)
      for (int m = edges[chosen[c]]; m; m &= m - 1) {
        int e = __builtin_ctz(m);
        assert(palette[e] == -1);
        palette[e] = c;
      }
    int color = 6;
    for (int &c : palette)
      if (c == -1)
        c = color++;
    assert(color == 15);
    bool direct = false;
    for (int root = 0; root < 7; ++root) {
      int labels[6], k = 0;
      for (int v = 0; v < 7; ++v)
        if (v != root)
          labels[k++] = v;
      direct |= sixShape([&](int i, int j) {
        return palette[ep[(1 << labels[i]) | (1 << labels[j])]];
      }) == 2;
    }
    assert(hit == direct);
  }
#endif
  return hit;
}
#endif
#ifdef CROSSCHECK
// Compare endpoint intersection with the connected components of the four
// repeated edges on all 765 labelled choices of two doubled colors.
void checkSixShapes() {
  int edges6[15], n = 0, checked = 0;
  for (int i = 0; i < 6; ++i)
    for (int j = i + 1; j < 6; ++j)
      edges6[n++] = (1 << i) | (1 << j);
  for (int a = 0; a < 15; ++a)
    for (int b = a + 1; b < 15; ++b)
      for (int c = a + 1; c < 15; ++c)
        for (int d = c + 1; d < 15; ++d) {
          if (b == c || b == d || (edges6[a] & edges6[b]) || (edges6[c] & edges6[d]))
            continue;
          int edgeSet[] = {edges6[a], edges6[b], edges6[c], edges6[d]};
          int component = edgeSet[0];
          for (int pass = 0; pass < 3; ++pass)
            for (int e : edgeSet)
              if (e & component)
                component |= e;
          int order = __builtin_popcount((unsigned)component);
          int all = edgeSet[0] | edgeSet[1] | edgeSet[2] | edgeSet[3];
          int expected = component == all ? (order == 4 ? 0 : 1) : (order == 3 ? 3 : 2);
          int k = 0;
          int actual = sixShape([&](int, int) {
            int e = k++;
            return e == b ? a : e == d ? c : e;
          });
          assert(actual == expected);
          ++checked;
        }
  assert(checked == 765);
}
#endif
bool otherShape(int value) { return value >= 0 && !(admissibleShapes & (1U << value)); }
bool excludedLocalSix(const int *p) {
  return otherShape(sixShape([&](int i, int j) { return col[p[i]][p[j]]; }));
}
int restrictedJoins(int options) {
  for (int x = 0; x < 6 && options; ++x)
    for (int y = x + 1; y < 6 && options; ++y) {
      int p[6], k = 0;
      for (int i = 0; i < 8; ++i)
        if (i != x && i != y)
          p[k++] = i;
      for (int v = options; v; v &= v - 1) {
        int c = __builtin_ctz(v);
        col[6][7] = c;
        if (excludedLocalSix(p))
          options ^= 1 << c;
      }
    }
  return options;
}
int fillBase(int a, int b, int i) {
  const int U[4][4] = {{0, 2, 1, 3}, {0, 2, 1, 4}, {0, 2, 4, 5}, {0, 4, 2, 5}};
  const auto &q = U[shape];
  if (a == 2 && b == 3)
    return 0;
  if (a == q[2] && b == q[3])
    return e6[q[0]][q[1]];
  return i;
}
#ifdef DUAL_WITNESSES
// Each of the two absent colors crosses the base six times. Among ten
// exterior vertices, at least two carry both. In modes 0 and 1, the seed
// contains all good duals, leaving respectively two or one bad dual to add.
vector<Star> badDuals;
vector<vector<uint64_t>> badNeighbors;
vector<uint16_t> badEdgeOptions;
map<Star, int> goodId;
int neededBad() { return mode == 2 ? 0 : 2 - mode; }
int seedOrder() { return mode == 0 ? 10 : 9; }
bool badStep(int n) {
  return n >= seedOrder() && n < seedOrder() + neededBad();
}
#endif
void nearGen(int i, int mask, Star &s) {
  if (i == 6) {
#ifdef DUAL_WITNESSES
    bool extra =
        neededBad() && (mask & repeated) && (mask & missing) == missing;
    if (!extra && ((mask & repeated) || !(mask & missing)))
#else
    if ((mask & repeated) || !(mask & missing))
#endif
      return;
    if (!eligible(7)) {
      for (int k = 0; k < 6; k++) {
        int m = 0;
        for (int u = 0; u < 7; u++)
          if (u != k)
            for (int v = u + 1; v < 7; v++)
              if (v != k)
                m |= 1 << col[u][v];
        if (__builtin_popcount(m) >= 14)
          return;
        if (admissibleShapes != 15 && __builtin_popcount(m) == 13) {
          int vertices[6], index = 0;
          for (int v = 0; v < 7; ++v)
            if (v != k)
              vertices[index++] = v;
          if (excludedLocalSix(vertices))
            return;
        }
      }
#ifdef DUAL_WITNESSES
      if (extra) {
        badDuals.push_back(s);
        return;
      }
#endif
      if ((mask & missing) == missing) {
        dualGood++;
        if (!mode)
          return;
      } else if (mode == 2)
        return;
      stars.insert(s);
    }
    return;
  }
  for (int c = 0; c < 15; c++)
    if (!(mask & (1 << c)) && !(incident[i] & (1 << c))) {
      col[i][6] = s.v[i] = c;
      nearGen(i + 1, mask | (1 << c), s);
    }
}
// Only the edge joining the two star centers remains uncolored. Cache
// the parts of each six- and seven-vertex test supplied by the first star.
struct PartialPair {
  unsigned seen = 0, repeated = 0;
  int first[15] = {}, existing[8] = {}, count = 0;
  int join[15], starEdge[6][15];
};
struct PairBase {
  unsigned fourColors[15];
  PartialPair five[6];
};
struct StarMasks {
  unsigned full, four[15], five[6];
};
StarMasks starMasks(const Star &b) {
  StarMasks mask{};
  for (int c : b.v)
    mask.full |= 1U << c;
  int k = 0;
  for (int i = 0; i < 6; i++) {
    mask.five[i] = mask.full ^ (1U << b.v[i]);
    for (int j = i + 1; j < 6; j++)
      mask.four[k++] = mask.five[i] ^ (1U << b.v[j]);
  }
  return mask;
}
PairBase pairBase(const Star &a) {
  PairBase base{};
  int k = 0;
  for (int i = 0; i < 6; i++) {
    for (int j = i + 1; j < 6; j++) {
      auto &colors = base.fourColors[k++];
      for (int x = 0; x < 6; x++) {
        if (x == i || x == j)
          continue;
        colors |= 1U << a.v[x];
        for (int y = x + 1; y < 6; y++)
          if (y != i && y != j)
            colors |= 1U << e6[x][y];
      }
    }
    // Local seven-set order: five retained base vertices, then A and B.
    auto &partial = base.five[i];
    int p[6], rank = 0;
    for (int x = 0; x < 6; x++)
      if (x != i)
        p[x] = rank++;
    auto add = [&](int c, int x, int y) {
      int pos = ep[(1 << x) | (1 << y)];
      if (partial.seen & (1U << c)) {
        if (partial.repeated & (1U << c)) {
          partial.count = -1;
          return;
        }
        partial.repeated |= 1U << c;
        partial.existing[partial.count++] =
            idx_global[(1 << partial.first[c]) | (1 << pos)];
      } else {
        partial.seen |= 1U << c;
        partial.first[c] = pos;
      }
    };
    for (int x = 0; x < 6 && partial.count >= 0; x++) {
      if (x == i)
        continue;
      add(a.v[x], p[x], 5);
      for (int y = x + 1; y < 6 && partial.count >= 0; y++)
        if (y != i)
          add(e6[x][y], p[x], p[y]);
    }
    if (partial.count < 0)
      continue;
    for (int c = 0; c < 15; c++) {
      int first = 1 << partial.first[c];
      partial.join[c] = idx_global[first | (1 << ep[96])];
      for (int x = 0; x < 6; x++)
        if (x != i)
          partial.starEdge[x][c] =
              idx_global[first | (1 << ep[(1 << p[x]) | 64])];
    }
  }
  return base;
}
int compatibleJoins(const PairBase &base, const Star &b, const StarMasks &mask,
                    unsigned options) {
  // Before coloring the joining edge, fourteen distinct colors already
  // win; with thirteen, every color absent from this subset wins.
  for (int k = 0; k < 15 && options; k++) {
    unsigned used = base.fourColors[k] | mask.four[k];
    int distinct = __builtin_popcount(used);
    if (distinct >= 14)
      return 0;
    if (distinct == 13)
      options &= used;
  }
  for (int i = 0; i < 6 && options; i++) {
    const auto &p = base.five[i];
    if (p.count < 0 || (p.repeated & mask.five[i]))
      continue;
    int count = p.count;
    copy_n(p.existing, count, chosen);
    for (int x = 0; x < 6; x++)
      if (x != i && (p.seen & (1U << b.v[x])))
        chosen[count++] = p.starEdge[x][b.v[x]];
    // A joining color is absent from both complete stars. It therefore
    // either adds no repeat, repeats a base edge, or creates a triple.
    unsigned absent = options & ~p.seen;
    if (absent && win(count))
      options ^= absent;
    for (unsigned q = options & p.seen & ~p.repeated; q; q &= q - 1) {
      int c = __builtin_ctz(q);
      chosen[count] = p.join[c];
      if (win(count + 1))
        options ^= 1U << c;
    }
  }
  return options;
}
#ifdef CROSSCHECK
int directJoins(unsigned used) {
  int scalar = 0;
  for (int c = 0; c < 15; c++)
    if (!(used & (1 << c))) {
      col[6][7] = c;
      int d = 0;
      while (d < 6 && !eligible(d))
        d++;
      if (d == 6) {
        bool has = false;
        for (int x = 0; x < 6 && !has; x++)
          for (int y = x + 1; y < 6 && !has; y++) {
            int z = 0;
            for (int i = 0; i < 8; i++)
              if (i != x && i != y)
                for (int j = i + 1; j < 8; j++)
                  if (j != x && j != y)
                    z |= 1 << col[i][j];
            has = __builtin_popcount(z) >= 14;
          }
        if (!has)
          scalar |= 1 << c;
      }
    }
  return scalar;
}
#endif
void extension() {
  int i = 0;
  for (int a = 0; a < 6; a++)
    for (int b = a + 1; b < 6; b++) {
      int c = fillBase(a, b, i);
      col[a][b] = e6[a][b] = e6[b][a] = c;
      incident[a] |= 1 << c;
      incident[b] |= 1 << c;
      i++;
    }
  int count[15] = {};
  for (int a = 0; a < 6; a++)
    for (int b = a + 1; b < 6; b++)
      count[e6[a][b]]++;
  for (int c = 0; c < 15; c++) {
    if (!count[c])
      missing |= 1 << c;
    if (count[c] == 2)
      repeated |= 1 << c;
  }
  assert(__builtin_popcount(missing) == 2 && __builtin_popcount(repeated) == 2);
  m0 = __builtin_ctz(missing);
  m1 = __builtin_ctz(missing & (missing - 1));
  Star s;
  nearGen(0, 0, s);
  fprintf(stderr, "%zu stars\n", stars.size());
  array<int, 6> p = {0, 1, 2, 3, 4, 5};

  do {
    array<int, 15> em;
    em.fill(-1);
    bool ok = true;

    for (int a = 0; a < 6; a++)
      for (int b = a + 1; b < 6; b++) {
        int c = e6[a][b], d = e6[p[a]][p[b]];
        if (em[c] != -1 && em[c] != d)
          ok = false;
        em[c] = d;
      }
    if (!ok)
      continue;
    em[m0] = m0;
    em[m1] = m1;
    group.push_back({p, em});
    em[m0] = m1;
    em[m1] = m0;
    group.push_back({p, em});
  } while (next_permutation(p.begin(), p.end()));
  set<Star> seen;
  for (auto a : stars)
    if (!seen.count(a)) {
      types.insert(a);
      for (auto [q, em] : group) {
        Star b;
        for (int k = 0; k < 6; k++)
          b.v[q[k]] = em[a.v[k]];
        seen.insert(b);
      }
    }

  vv.assign(stars.begin(), stars.end());
  int n = vv.size();
  map<Star, int> order;
  for (int u = 0; u < n; u++)
    order[vv[u]] = u;

  auto permute = [&](Star a, const auto &T) {
    Star b;
    for (int l = 0; l < 6; l++)
      b.v[T.p[l]] = T.em[a.v[l]];
    return b;
  };
#ifdef DUAL_WITNESSES
  goodId = order;
  const int badCount = badDuals.size();
  const size_t words = (badCount + 63) / 64;
  badNeighbors.assign(n, vector<uint64_t>(words));
  badEdgeOptions.resize(size_t(n) * badCount);
  map<Star, int> badId;
  vector<StarMasks> badMasks;
  for (int i = 0; i < badCount; ++i) {
    badId.emplace(badDuals[i], i);
    badMasks.push_back(starMasks(badDuals[i]));
  }
  vector<vector<int>> badMove(group.size());
  for (size_t t = 0; t < group.size(); ++t)
    for (const Star &b : badDuals)
      badMove[t].push_back(badId.at(permute(b, group[t])));
#endif
  allowed.assign(n * n, 0);
  int edgecount = 0;
  vector<StarMasks> masks;
  for (const Star &b : vv)
    masks.push_back(starMasks(b));
#ifdef CROSSCHECK
  unsigned long long checkedPairs = 0;
#endif
  for (auto A : types) {
    auto base = pairBase(A);
    vector<pair<int, int>> nb;
    int av = 0;
    for (int i = 0; i < 6; i++)
      col[i][6] = A.v[i], av |= 1 << A.v[i];
    for (int bIndex = 0; bIndex < n; bIndex++) {
      const auto &B = vv[bIndex];
      int v = av;
      bool ok = true;
      for (int i = 0; i < 6; i++) {
        col[i][7] = B.v[i];
        if (A.v[i] == B.v[i])
          ok = false;
        v |= 1 << B.v[i];
      }
      if (!ok)
        continue;
      int options = compatibleJoins(base, B, masks[bIndex], 32767U & ~v);
#ifdef CROSSCHECK
      if (checkedPairs++ < 4096 || checkedPairs % 65521 == 0) {
        assert(directJoins(v) == options);
      }
#endif
      if (options && admissibleShapes != 15)
        options = restrictedJoins(options);
      if (options)
        nb.emplace_back(bIndex, options);
    }
#ifdef DUAL_WITNESSES
    vector<pair<int, int>> badPartners;
    for (int j = 0; j < badCount; ++j) {
      const Star &b = badDuals[j];
      bool proper = true;
      for (int i = 0; i < 6; ++i) {
        col[i][7] = b.v[i];
        if (A.v[i] == b.v[i])
          proper = false;
      }
      if (!proper)
        continue;
      int opts = compatibleJoins(base, b, badMasks[j],
                                 32767U & ~(av | badMasks[j].full));
#ifdef CROSSCHECK
      if (j < 4 || j % 4093 == 0)
        assert(directJoins(av | badMasks[j].full) == opts);
#endif
      if (admissibleShapes != 15 && opts)
        opts = restrictedJoins(opts);
      if (opts)
        badPartners.emplace_back(j, opts);
    }
#endif
    set<int> seen;
    for (auto &T : group) {
      int u = order.at(permute(A, T));
      if (!seen.insert(u).second)
        continue;
#ifdef DUAL_WITNESSES
      const auto &move = badMove[&T - group.data()];
      for (auto [j, opts] : badPartners) {
        unsigned k = move[j];
        unsigned mapped = 0;
        for (int x = opts; x; x &= x - 1)
          mapped |= 1U << T.em[__builtin_ctz(x)];
        badEdgeOptions[size_t(u) * badCount + k] = mapped;
        badNeighbors[u][k / 64] |= uint64_t(1) << (k % 64);
      }
#endif
      for (auto [v, opts] : nb) {
        int w = order.at(permute(vv[v], T));
        int m = 0;
        for (int b = opts; b; b &= b - 1)
          m |= 1 << T.em[__builtin_ctz(b)];
        allowed[u * n + w] = m;
      }
      edgecount += nb.size();
    }
  }
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++)
      assert(allowed[i * n + j] == allowed[j * n + i]);
  const int singles[4] = {6496, 18890, 12828, 14872},
            duals[4] = {0, 440, 52, 86};
  int expectedSingles = singles[shape], expectedDuals = duals[shape];
  struct Counts { unsigned mask; int singles[4], duals[4]; };
  const Counts restrictions[] = {
      {2, {0,8228,0,0}, {0,272,0,0}},
      {4, {0,0,2216,0}, {0,0,0,0}},
      {8, {0,0,0,3208}, {0,0,0,2}},
      {6, {0,12396,8880,0}, {0,332,40,0}},
      {10, {0,13152,0,10856}, {0,380,0,74}},
      {12, {0,0,4360,5368}, {0,0,12,14}},
      {14, {0,18112,12536,14512}, {0,440,52,86}}};
  for (const Counts &r : restrictions)
    if (r.mask == admissibleShapes) {
      expectedSingles = r.singles[shape];
      expectedDuals = r.duals[shape];
    }
#ifdef SETTLED_DUAL
  assert(n <= (mode == 2 ? 0 : expectedSingles) + (mode ? expectedDuals : 0));
  assert(dualGood <= expectedDuals);
  if (shape == 2)
    assert(dualGood == 0);
#else
  assert(n == (mode == 2 ? 0 : expectedSingles) + (mode ? expectedDuals : 0) &&
         dualGood == expectedDuals);
#endif
#ifndef SETTLED_DUAL
  if (!shape && !mode)
    assert(types.size() == 206 && group.size() == 32);
#endif
  printf("Compatible pairs: %d\n", edgecount / 2);
}
using Mat = array<array<int, 16>, 16>;
Mat Color;
struct Deck {
  array<pair<int, int>, 21> e;
};
vector<Deck> deck[16][16];
vector<vector<pair<int, int>>> six[16][16];
bool success(int z, int u) {
  for (auto &d : deck[z][u]) {
    int first[15] = {}, n = 0;
    bool bad = false;
    for (int i = 0; i < 21; i++) {
      auto [a, b] = d.e[i];
      int c = Color[a][b];
      if (first[c] < 0) {
        bad = true;
        break;
      }
      if (first[c] > 0) {
        chosen[n++] = idx_global[(1 << (first[c] - 1)) | (1 << i)];
        first[c] = -1;
      } else
        first[c] = i + 1;
    }
    if (!bad && win(n))
      return true;
  }
  for (auto &S : six[z][u]) {
    int cm = 0;
    for (auto [a, b] : S)
      cm |= 1 << Color[a][b];
    if (__builtin_popcount(cm) >= 14)
      return true;
    if (admissibleShapes != 15 && __builtin_popcount(cm) == 13) {
      int k = 0;
      if (otherShape(sixShape([&](int, int) {
            auto [a, b] = S[k++];
            return Color[a][b];
          })))
        return true;
    }
  }
  return false;
}
int N, slot[6], path[6], cap = 4;

long long histE[6] = {}, histB[6] = {};
vector<int> avail[7][6];
void checkSeed();
void search(int d, int used[]);
#ifdef DUAL_WITNESSES
vector<uint64_t> commonBad[4];
vector<int> leafBad;
bool selectBad(int d, int star) {
  if (!neededBad())
    return true;
  const auto &incoming = badNeighbors[star];
  auto &out = commonBad[d];
  if (!d) {
    out = incoming;
    return true;
  }
  out.resize(incoming.size());
  uint64_t evidence = 0;
  for (size_t i = 0; i < out.size(); ++i) {
    out[i] = commonBad[d - 1][i] & incoming[i];
    evidence |= out[i];
  }
  if (!evidence)
    return false;
  if (d + 1 == cap) {
    leafBad.clear();
    for (size_t i = 0; i < out.size(); ++i)
      for (auto v = out[i]; v; v &= v - 1)
        leafBad.push_back(64 * i + __builtin_ctzll(v));
    return leafBad.size() >= unsigned(neededBad());
  }
  return true;
}
bool possibleBad(int used[]) {
  if (!neededBad())
    return true;
  int accepted = 0;
  for (int id : leafBad) {
    unsigned colors = 0;
    bool all = true;
    for (int k = 0; k < cap; ++k) {
      unsigned opts =
          badEdgeOptions[size_t(path[k]) * badDuals.size() + id] & ~used[k];
      if (!opts) {
        all = false;
        break;
      }
      colors |= opts;
    }
    if (all && __builtin_popcount(colors) >= cap && ++accepted == neededBad())
      return true;
  }
  return false;
}
#endif
void paint(int d, int u, int used[]) {
#ifdef DUAL_WITNESSES
  if (d + 1 == cap && !possibleBad(used))
    return;
#endif
  int z = d + 6;
  if (u >= d) {
    histE[d]++;
    if (d + 1 < cap)
      search(d + 1, used);
    else
      checkSeed();
    return;
  }
  int av = allowed[path[u] * N + path[d]] & ~(used[u] | used[d]);
  for (; av; av &= av - 1) {
    int c = __builtin_ctz(av);
    used[d] ^= 1 << c;
    used[u] ^= 1 << c;
    Color[u + 6][z] = c;
    if (u == 0 || !success(z, u + 6))
      paint(d, u + 1, used);
    used[d] ^= 1 << c;
    used[u] ^= 1 << c;
  }
}
void search(int d, int used[]) {
  for (int v : avail[d][d]) {

    path[d] = v;
    int mask = 0;
    for (int x = 0; x < 6; x++) {
      Color[x][d + 6] = vv[v].v[x];
      mask |= 1 << vv[v].v[x];
    }
    used[d] = mask;
    bool empty = false;
    for (int j = d + 1; j < cap; j++) {
      auto &t = avail[d + 1][j];
      t.clear();
      for (int w : avail[d][j])
        if (allowed[v * N + w])
          t.push_back(w);
      if (t.empty()) {
        empty = true;
        break;
      }
    }
    if (empty)
      continue;
#ifdef DUAL_WITNESSES
    if (!selectBad(d, v))
      continue;
#endif
    histB[d]++;
    paint(d, 0, used);
  }
}
void prepare() {
  int i = 0;
  for (int a = 0; a < 6; a++)
    for (int b = a + 1; b < 6; b++) {
      int c = fillBase(a, b, i);
      Color[a][b] = c;
      i++;
    }
  for (int z = 6; z < 10; z++)
    for (int m = 0; m < (1 << z); m++)
      if (__builtin_popcount(m) == 6 || __builtin_popcount(m) == 5) {
        int k = __builtin_popcount(m), t = 0;
        Deck d;
        vector<pair<int, int>> S;
        for (int a = 0; a <= z; a++)
          if (a == z || (m & (1 << a)))
            for (int b = a + 1; b <= z; b++)
              if (b == z || (m & (1 << b))) {
                if (k == 6)
                  d.e[t++] = {a, b};
                else
                  S.emplace_back(a, b);
              }
        int u = 31 - __builtin_clz(m);
        if (u > 6) {
          if (k == 6)
            deck[z][u].push_back(d);
          else
            six[z][u].push_back(S);
        }
      }
}

using Seed = array<unsigned char, 45>;
set<Seed> seeds;
long long sizes[17] = {};
Mat C;
int present[16] = {};
struct Test {
  int t[21];
};
vector<Test> sixChecks[16][16], sevenChecks[16][16];
int sequence[16][16];
void initExtensions() {
  for (int n = 8; n < 16; n++) {
    int forced = 0;
    vector<int> p = {forced};
    for (int i = 6; i < n; i++)
      p.push_back(i);
    for (int i = 0; i < 6; i++)
      if (i != forced)
        p.push_back(i);
#ifdef DUAL_WITNESSES
    if (badStep(n))
      for (int j = 0; j < n; ++j)
        p[j] = j;
#endif
    for (int j = 0; j < n; j++)
      sequence[n][j] = p[j];
    for (int m = 0; m < (1 << n); m++) {
      int k = __builtin_popcount(m);
      if (k != 5 && k != 6)
        continue;
      vector<int> pts;
      for (int j = 0; j < n; j++)
        if (m & (1 << j))
          pts.push_back(p[j]);
      pts.push_back(n);
      Test t{};
      int h = 0;
      for (int a = 0; a <= k; a++)
        for (int b = a + 1; b <= k; b++)
          t.t[h++] = 16 * pts[a] + pts[b];
      (k == 5 ? sixChecks : sevenChecks)[n][31 - __builtin_clz(m)].push_back(t);
    }
  }
}
#ifdef CROSSCHECK
bool slowWin(int n, int depth) {
  for (auto &t : sevenChecks[n][depth]) {
    int first[15] = {}, q = 0;
    bool triple = false;
    for (int i = 0; i < 21; i++) {
      int k = t.t[i], c = C[k / 16][k % 16], a = first[c];
      if (a < 0) {
        triple = true;
        break;
      }
      if (a) {
        chosen[q++] = idx_global[(1 << (a - 1)) | (1 << i)];
        first[c] = -1;
      } else
        first[c] = i + 1;
    }
    if (!triple && win(q))
      return true;
  }
  for (auto &t : sixChecks[n][depth]) {
    int mask = 0;
    for (int i = 0; i < 15; i++) {
      int k = t.t[i];
      mask |= 1 << C[k / 16][k % 16];
    }
    if (__builtin_popcount(mask) >= 14)
      return true;
    if (admissibleShapes != 15 && __builtin_popcount(mask) == 13) {
      int k = 0;
      if (otherShape(sixShape([&](int, int) {
            int e = t.t[k++];
            return C[e / 16][e % 16];
          })))
        return true;
    }
  }
  return false;
}
#endif

// The colored old edges of a five- or six-subset stay fixed while a new
// vertex is attached. For each partial star only its new colors vary.
struct FivePointTest {
  unsigned oldColors;
  array<unsigned char, 5> vertex;
  int distinct;
};
struct SixPointTest {
  unsigned doubled;
  unsigned char oldDoubles[8], oldDoubleCount;
  unsigned char vertex[6], newPair[6][15];
};
vector<FivePointTest> fivePointTests[16][16];
vector<SixPointTest> sixPointTests[16][16];
int requiredColors[16], suffixColors[16][17];
// Crossing pairs inject into the complement. At equality the new vertex
// must use that color on exactly one of its edges to this selected set.
bool prepareVertex(int n) {
  int req = 0;
  for (int c = 0; c < 15; c++) {
    int lacking = 0;
    for (int a = 0; a < n; a++)
      lacking += !(present[a] & (1 << c));
    if (lacking > 16 - n)
      return false;
    if (lacking == 16 - n)
      req |= 1 << c;
  }
  requiredColors[n] = req;
  suffixColors[n][n] = 0;
  for (int i = n - 1; i >= 0; i--)
    suffixColors[n][i] =
        suffixColors[n][i + 1] | (32767 ^ present[sequence[n][i]]);
  for (int d = 4; d < n; d++) {
    auto &five = fivePointTests[n][d];
    five.clear();
    for (auto &t : sixChecks[n][d]) {
      FivePointTest v{};
      int j = 0;
      for (int k = 0; k < 15; k++) {
        int a = t.t[k] / 16, b = t.t[k] % 16;
        if (b == n)
          v.vertex[j++] = a;
        else
          v.oldColors |= 1U << C[a][b];
      }
      v.distinct = __builtin_popcount(v.oldColors);
      if (v.distinct >= (admissibleShapes != 15 ? 8 : 9))
        five.push_back(v);
    }
    auto &six = sixPointTests[n][d];
    six.clear();
    for (auto &t : sevenChecks[n][d]) {
      SixPointTest v{};
      int first[15] = {}, starPos[6], j = 0;
      bool triple = false;
      for (int k = 0; k < 21; k++) {
        int a = t.t[k] / 16, b = t.t[k] % 16;
        if (b == n) {
          v.vertex[j] = a;
          starPos[j++] = k;
          continue;
        }
        int c = C[a][b];
        if (first[c] < 0) {
          triple = true;
          break;
        }
        if (first[c]) {
          v.oldDoubles[v.oldDoubleCount++] =
              idx_global[(1 << (first[c] - 1)) | (1 << k)];
          v.doubled |= 1U << c;
          first[c] = -1;
        } else
          first[c] = k + 1;
      }
      if (triple)
        continue;
      for (int i = 0; i < 6; i++)
        for (int c = 0; c < 15; c++)
          v.newPair[i][c] =
              first[c] > 0
                  ? idx_global[(1 << (first[c] - 1)) | (1 << starPos[i])]
                  : 255;
      six.push_back(v);
    }
  }
  return true;
}
bool fastNewWin(int n, int depth) {
  for (const auto &v : fivePointTests[n][depth]) {
    unsigned seen = 0;
    for (int a : v.vertex)
      seen |= 1U << C[a][n];
    int distinct = v.distinct + 5 - __builtin_popcount(seen & v.oldColors);
    if (distinct >= 14)
      return true;
    if (admissibleShapes != 15 && distinct == 13 &&
        otherShape(sixShape([&](int i, int j) {
          return C[v.vertex[i]][j == 5 ? n : v.vertex[j]];
        })))
      return true;
  }
  for (const auto &v : sixPointTests[n][depth]) {
    int colors[6];
    unsigned seen = 0;
    for (int i = 0; i < 6; i++) {
      colors[i] = C[v.vertex[i]][n];
      seen |= 1U << colors[i];
    }
    if (seen & v.doubled)
      continue;
    int count = 0;
    for (int i = 0; i < v.oldDoubleCount; i++)
      chosen[count++] = v.oldDoubles[i];
    for (int i = 0; i < 6; i++) {
      int p = v.newPair[i][colors[i]];
      if (p != 255)
        chosen[count++] = p;
    }
    if (win(count))
      return true;
  }
  return false;
}
bool newWin(int n, int depth) {
  bool found = fastNewWin(n, depth);
#ifdef CROSSCHECK
  assert(found == slowWin(n, depth));
#endif
  return found;
}
#ifdef DUAL_WITNESSES
vector<int> candidates;
int previousBad = -1;
array<int, 4> seedStars{};
int toSeed(int partner, int id) {
  return badEdgeOptions[size_t(seedStars[partner]) * badDuals.size() + id] &
         ~present[6 + partner];
}
bool findBadCandidates() {
  if (!neededBad())
    return true;

  for (int i = 0; i < cap; ++i) {
    Star a;
    for (int j = 0; j < 6; ++j)
      a.v[j] = C[j][6 + i];
    seedStars[i] = goodId.at(a);
  }
  candidates.clear();
  for (size_t j = 0; j < badNeighbors[seedStars[0]].size(); ++j) {
    uint64_t common = badNeighbors[seedStars[0]][j];
    for (int k = 1; k < cap; ++k)
      common &= badNeighbors[seedStars[k]][j];
    while (common) {
      int id = 64 * j + __builtin_ctzll(common);
      unsigned possible = 0;
      bool all = true;
      for (int i = 0; i < cap; ++i) {
        int options = toSeed(i, id);
        if (!options) {
          all = false;
          break;
        }
        possible |= options;
      }
      if (all && __builtin_popcount(possible) >= cap)
        candidates.push_back(id);
      common &= common - 1;
    }
  }
  if (neededBad() == 1)
    return !candidates.empty();
  for (size_t i = 1; i < candidates.size(); ++i)
    for (size_t j = 0; j < i; ++j) {
      bool disjoint = true;
      for (int b = 0; b < 6; ++b)
        if (badDuals[candidates[i]].v[b] == badDuals[candidates[j]].v[b])
          disjoint = false;
      if (disjoint)
        return true;
    }
  return false;
}

void addVertex(int n, int depth, int used);
void addBadDual(int n) {
  // The required distinct witnesses can be named in increasing star order.
  const int previous = previousBad;
  for (int id : candidates) {
    if (id <= previous)
      continue;
    const Star &s = badDuals[id];
    unsigned used = 0;
    bool proper = true;
    for (int i = 0; i < 6; ++i) {
      used |= 1U << s.v[i];
      if (present[i] & (1 << s.v[i]))
        proper = false;
    }
    if (!proper)
      continue;
    for (int i = 0; i < 6; ++i) {
      C[i][n] = C[n][i] = s.v[i];
      present[i] ^= 1 << s.v[i];
    }
    present[n] = used;
    previousBad = id;
    addVertex(n, 6, used);
    present[n] = 0;
    for (int i = 0; i < 6; ++i)
      present[i] ^= 1 << s.v[i];
  }
  previousBad = previous;
}
#endif
void addVertex(int n, int depth, int used) {
  if (!depth && !prepareVertex(n))
    return;
#ifdef DUAL_WITNESSES
  if (!depth && badStep(n)) {
    addBadDual(n);
    return;
  }
#endif
  int mandatory = requiredColors[n] & ~used;
  if ((mandatory & ~suffixColors[n][depth]) ||
      __builtin_popcount((unsigned)mandatory) > n - depth)
    return;
  if (depth == n) {
    ++sizes[n + 1];
    if (n < 15)
      addVertex(n + 1, 0, 0);
    return;
  }
  int a = sequence[n][depth];
  int avail = 32767 & ~(present[a] | used);
  if (!depth) {
    // At vertex 0 every absent matching color forces an outside partner.
    if (avail & (1 << m0))
      avail = 1 << m0;
    else if (avail & (1 << m1))
      avail = 1 << m1;
    else
      avail &= -avail;
  }
#ifdef DUAL_WITNESSES
  if (badStep(n) && a >= 6 && a < cap + 6)
    avail &= toSeed(a - 6, previousBad);
#endif
  // Any mandatory color unavailable at all later positions must occur here.
  int lastChance = mandatory & ~suffixColors[n][depth + 1];
  if (lastChance) {
    if (lastChance & (lastChance - 1))
      return;
    avail &= lastChance;
  }
  if (__builtin_popcount((unsigned)mandatory) == n - depth)
    avail &= mandatory;
  for (; avail; avail &= avail - 1) {
    int c = __builtin_ctz(avail);
    C[a][n] = C[n][a] = c;
    present[a] ^= 1 << c;
    present[n] ^= 1 << c;
    if (depth < 4 || !newWin(n, depth))
      addVertex(n, depth + 1, used | (1 << c));
    present[a] ^= 1 << c;
    present[n] ^= 1 << c;
  }
}
void checkSeed() {
  Seed key;
  key.fill(15);
  for (auto &T : group) {
    array<int, 10> p;
    for (int i = 0; i < 6; i++)
      p[i] = T.p[i];
    if (mode) {
      vector<pair<array<int, 6>, int>> order;
      for (int i = 0; i < cap; i++) {
        array<int, 6> r;
        for (int j = 0; j < 6; j++)
          r[T.p[j]] = T.em[Color[j][6 + i]];
        order.emplace_back(r, i);
      }
      sort(order.begin(), order.end());
      for (int y = 0; y < cap; y++)
        p[6 + order[y].second] = 6 + y;
    } else {
      bool stabilizes = true;
      for (int i = 0; i < 4; i++) {
        int j = 0;
        while (j < 4 &&
               slot[j] != (T.p[slot[i] % 6] +
                           (T.em[slot[i] < 6 ? m0 : m1] == m1 ? 6 : 0)))
          j++;
        if (j == 4) {
          stabilizes = false;
          break;
        }
        p[6 + i] = 6 + j;
      }
      if (!stabilizes)
        continue;
    }
    Seed s;
    s.fill(15);
    Mat m;
    for (int i = 0; i < cap + 6; i++)
      for (int j = i + 1; j < cap + 6; j++)
        m[p[i]][p[j]] = m[p[j]][p[i]] = T.em[Color[i][j]];
    int z = 0;
    for (int i = 0; i < cap + 6; i++)
      for (int j = i + 1; j < cap + 6; j++)
        s[z++] = m[i][j];
    key = min(key, s);
  }
  if (!seeds.insert(key).second)
    return;
  memset(present, 0, sizeof present);
  int z = 0;
  for (int i = 0; i < cap + 6; i++)
    for (int j = i + 1; j < cap + 6; j++) {
      int c = C[i][j] = C[j][i] = key[z++];
      assert(!(present[i] & (1 << c)) && !(present[j] & (1 << c)));
      present[i] |= 1 << c;
      present[j] |= 1 << c;
    }
#ifdef DUAL_WITNESSES
  if (!findBadCandidates())
    return;
#endif
  addVertex(cap + 6, 0, 0);
}
int main(int argc, char **argv) {
  if (argc < 3 || argc > 6)
    return 2;
  int shard = atoi(argv[1]), shards = atoi(argv[2]);
  if (shards > 20 || shards <= 0 || shard < 0 || shard >= shards)
    return 2;
  if (argc >= 4) {
    if (strlen(argv[3]) != 1 || argv[3][0] < '0' || argv[3][0] > '3')
      return 2;
    shape = atoi(argv[3]);
  }
  if (argc >= 5) {
    if (strlen(argv[4]) != 1 || argv[4][0] < '0' || argv[4][0] > '2')
      return 2;
    mode = atoi(argv[4]);
  }
  if (argc == 6) {
    const char *restriction = argv[5];
    if (!strcmp(restriction, "single-shape"))
      admissibleShapes = 1U << shape;
    else if (!strcmp(restriction, "1,2"))
      admissibleShapes = 6;
    else if (!strcmp(restriction, "1,3"))
      admissibleShapes = 10;
    else if (!strcmp(restriction, "2,3"))
      admissibleShapes = 12;
    else if (!strcmp(restriction, "1,2,3"))
      admissibleShapes = 14;
    else
      return 2;
    if (!shape || !(admissibleShapes & (1U << shape)))
      return 2;
    printf("Conditional run: base %d, admitted shape mask %u (bit k allows "
           "shape k).\n",
           shape, admissibleShapes);
  }
  int id = 0;
  for (int i = 0; i < 7; i++)
    for (int j = i + 1; j < 7; j++) {
      edge[id] = 1 << i | 1 << j;
      ep[edge[id]] = id;
      id++;
    }
  int t = 0;
  map<int, int> idx;
  for (int i = 0; i < 21; i++)
    for (int j = i + 1; j < 21; j++)
      if (!(edge[i] & edge[j])) {
        edges[t] = (1 << i) | (1 << j);
        idx[edges[t]] = t;
        t++;
      }
  int s = 0;
  for (int r = 0; r < 7; r++)
    for (int a = 0; a < 128; a++) {
      int rem = 127 ^ (1 << r), b = rem ^ a;
      if (a > b || (a & ~rem) || __builtin_popcount(a) != 3)
        continue;
      int w[21];
      for (int i = 0; i < 21; i++) {
        int m = edge[i];
        int c = (m & (1 << r)) ? (m & a ? 0 : 1)
                               : ((m & a) == m   ? 2
                                  : (m & b) == m ? 4
                                                 : 3);
        w[i] = c;
      }
      for (int z = 0; z < 105; z++) {
        int m = edges[z], q = w[__builtin_ctz(m)],
            j = w[__builtin_ctz(m & (m - 1))];
        if (q > j)
          swap(q, j);
        int tbl[5][5] = {{14, 14, 14, 13, 12},
                         {14, 14, 10, 9, 14},
                         {14, 14, 14, 7, 6},
                         {14, 14, 14, 4, 3},
                         {14, 14, 14, 14, 14}};
        columns[s][z] = tbl[q][j];
      }
      s++;
    }
  for (auto [b, t] : idx)
    idx_global[b] = t;

#ifdef SETTLED_DUAL
  puts("Using the previously settled path-plus-edge case with a dual partner.");
  prepareDualTest();
#endif
  prepareSplitCosts();
#ifdef FULL_PROFILES
  initProfiles();
#endif
#ifdef CROSSCHECK
  checkSixShapes();
  for (unsigned seed = 1, k = 0; k < 200000; k++) {
    int n = k % 11;
    for (int z = 0; z < n; z++) {
      seed = 1664525u * seed + 1013904223;
      chosen[z] = (seed >> 8) % 105;
    }
    assert(winsBySplit(n) == winsIndividually(n));
  }
#endif
#ifdef DUAL_WITNESSES
  if (neededBad())
    puts("Dual-partner filter active; seed totals include its necessary "
         "conditions.");
#endif
  extension();
  prepare();
  N = vv.size();

  set<array<int, 4>> reached;
  initExtensions();
  if (mode) {
    cap = mode == 1 ? 3 : 2;
    vector<int> dual, single0, single1;
    for (int i = 0; i < N; i++) {
      int mask = 0;
      for (int c : vv[i].v)
        mask |= 1 << c;
      if ((mask & missing) == missing)
        dual.push_back(i);
      else if (mask & (1 << m0))
        single0.push_back(i);
      else
        single1.push_back(i);
    }
    // It suffices to anchor the first dual star up to a base automorphism.
    // In mixed mode its two companions are distinguished by m0 and m1. If
    // a symmetry swaps these colors the companions are relabeled accordingly.
    for (int i : dual)
      if (types.count(vv[i]))
        avail[0][0].push_back(i);
    auto all = avail[0][0];
    avail[0][0].clear();
    int index = 0;
    for (int i : all)
      if ((index++ % shards) == shard)
        avail[0][0].push_back(i);
    if (mode == 1) {
      avail[0][1] = single0;
      avail[0][2] = single1;
    } else
      avail[0][1] = dual;
    int used[6] = {};
    search(0, used);
    printf("Dual mode %d, %zu base-orbit anchors; %lld labeled seeds on this "
           "shard, %zu inequivalent; surviving extensions:",
           mode, all.size(), histE[cap - 1], seeds.size());
    for (int j = cap + 7; j <= 16; j++)
      printf(" %lld", sizes[j]);
    puts("");
    return sizes[16] ? 1 : 0;
  }
  int sequenceId = 0;
  long long allSeeds = 0;
  for (int a = 0; a < 6; a++)
    for (int b = a + 1; b < 6; b++)
      for (int c = 6; c < 12; c++)
        for (int d = c + 1; d < 12; d++) {
          array<int, 4> slots = {a, b, c, d};
          if (reached.count(slots))
            continue;
          for (auto &T : group) {
            auto p = slots;
            for (int &x : p)
              x = T.p[x % 6] + (T.em[x < 6 ? m0 : m1] == m1 ? 6 : 0);
            sort(p.begin(), p.end());
            reached.insert(p);
          }
          if ((sequenceId++ % shards) != shard)
            continue;
          seeds.clear();
          memset(histE, 0, sizeof histE);
          memset(histB, 0, sizeof histB);
          // Smaller vertex domains first. Symmetry of the selected set is still
          // used at the seed.
          sort(slots.begin(), slots.end(), [&](int i, int j) {
            auto count = [&](int k) {
              int v = 0;
              for (auto &r : vv)
                if (r.v[k % 6] == (k < 6 ? m0 : m1))
                  v++;
              return v;
            };
            return count(i) < count(j);
          });
          for (int i = 0; i < 4; i++) {
            slot[i] = slots[i];
            avail[0][i].clear();
            for (int j = 0; j < N; j++)
              if (vv[j].v[slot[i] % 6] == (slot[i] < 6 ? m0 : m1))
                avail[0][i].push_back(j);
          }
          int used[6] = {};
          search(0, used);
          printf("Template %d (%d %d %d %d): %lld labeled, %zu inequivalent "
                 "seeds.\n",
                 sequenceId - 1, slot[0], slot[1], slot[2], slot[3], histE[3],
                 seeds.size());
          fflush(stdout);
          allSeeds += histE[3];
        }
  assert(reached.size() == 225);
  if (!shape)
    assert(sequenceId == 20);
  printf("Covered %d template orbits (%lld labeled seeds on this shard); "
         "surviving orders 11..16:",
         sequenceId, allSeeds);
  for (int k = 11; k <= 16; k++)
    printf(" %lld", sizes[k]);
  puts("");
  return sizes[16] ? 1 : 0;
}
