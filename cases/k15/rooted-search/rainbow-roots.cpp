// For a rainbow six on vertices 0,...,5, seek a winning singleton among
// the first rootCount base vertices. An exterior star uses six distinct colors.
#include <algorithm>
#include <array>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <map>
#include <string>
#include <vector>
using namespace std;
using Star = array<int, 6>;
using Perm = array<int, 6>;
constexpr int keys[] = {
#include "../../k16/rainbow-six/winning_profiles.inc"
};
constexpr int powers[] = {1, 5, 25, 125, 625, 3125, 15625, 78125, 0, 390625};
constexpr int doubleKind[5][5] = {{9, 9, 9, 7, 6},
                                  {9, 9, 5, 4, 9},
                                  {9, 9, 9, 3, 2},
                                  {9, 9, 9, 1, 0},
                                  {9, 9, 9, 9, 9}};
int base[6][6], incident[6], col[8][8], edgeMask[21], rootCount;
int decks[8][21][2], roots[8];
int doubleRole[21][21][70];
bool winningProfile[390625], narrowProfile[390625];
vector<Star> stars;
vector<int> reps;
vector<Perm> symmetries;
map<Star, int> indexOf;
// Number the 15 base edges and build each seven-vertex restriction. The
// admissible root bits follow the vertex labels after deleting a point.
void initialize() {
  int n = 0;
  for (int i = 0; i < 6; i++)
    for (int j = i + 1; j < 6; j++) {
      base[i][j] = base[j][i] = col[i][j] = n;
      incident[i] |= 1 << n;
      incident[j] |= 1 << n;
      n++;
    }
  for (int d = 0; d < 8; d++) {
    int pts[7], used = 0;
    for (int i = 0; i < 8; i++)
      if (i != d) {
        if (i < rootCount)
          roots[d] |= 1 << used;
        pts[used++] = i;
      }
    int e = 0;
    for (int i = 0; i < 7; i++)
      for (int j = i + 1; j < 7; j++) {
        decks[d][e][0] = pts[i];
        decks[d][e][1] = pts[j];
        edgeMask[e++] = (1 << i) | (1 << j);
      }
  }
  int t = 0;
  for (int r = 0; r < 7; r++)
    for (int a = 0; a < 128; a++) {
      int b = 127 ^ a ^ (1 << r);
      if ((a >> r & 1) || __builtin_popcount((unsigned)a) != 3 || a > b)
        continue;
      int edgeRole[21];
      for (int e = 0; e < 21; e++) {
        int m = edgeMask[e];
        edgeRole[e] = (m >> r & 1) ? ((m & a) ? 0 : 1)
                                   : (m == (m & a) ? 2
                                      : (m & a)    ? 3
                                                   : 4);
      }
      for (int i = 0; i < 21; i++)
        for (int j = 0; j < 21; j++) {
          auto [l, h] = minmax(edgeRole[i], edgeRole[j]);
          doubleRole[i][j][t] = doubleKind[l][h];
        }
      t++;
    }
  assert(t == 70);
  for (int x : keys)
    winningProfile[x] = true;
  int flip[] = {3, 1, 2, 0, 7, 6, 5, 4};
  for (const char *s :
       {"00021030", "10010121", "10011120", "20000211", "20001210"}) {
    int a = 0, b = 0;
    for (int i = 0; i < 8; i++) {
      a += (s[i] - '0') * powers[i];
      b += (s[flip[i]] - '0') * powers[i];
    }
    narrowProfile[a] = narrowProfile[b] = true;
  }
  Perm p = {0, 1, 2, 3, 4, 5};
  do {
    bool keep = true;
    for (int i = 0; i < rootCount; i++)
      if (p[i] >= rootCount)
        keep = false;
    if (keep)
      symmetries.push_back(p);
  } while (next_permutation(p.begin(), p.end()));
}
// An internal triple occurrence disables the seven-set test. For every
// selected singleton try all ten splits; two narrow splits must use the
// very same singleton.
bool winningDoubles(unsigned candidateRoots, const int *const *pairRole,
                    int n) {
  for (unsigned rs = candidateRoots; rs; rs &= rs - 1) {
    int r = __builtin_ctz(rs), narrow = 0;
    for (int t = 10 * r; t < 10 * r + 10; t++) {
      int code = 0, h = 0, j = 0;
      for (int i = 0; i < n; i++) {
        int s = pairRole[i][t];
        if (s == 9) {
          code = 390625;
          break;
        }
        code += powers[s];
        h += s >= 4;
        j += s == 1 || s == 2;
      }
      if (code >= 390625)
        continue;
      if (h + 3 * j < 4 || winningProfile[code] || (h == 2 && j == 1) ||
          (h == 0 && j == 2))
        return true;
      if (narrowProfile[code] && ++narrow == 2)
        return true;
    }
  }
  return false;
}
bool wins(int drop) {
  int first[15] = {}, n = 0;
  const int *pairRole[11];
  for (int i = 0; i < 21; i++) {
    auto &pt = decks[drop][i];
    int c = col[pt[0]][pt[1]];
    if (first[c] < 0)
      return false;
    if (!first[c])
      first[c] = i + 1;
    else {
      pairRole[n++] = doubleRole[first[c] - 1][i];
      first[c] = -1;
    }
  }
  return winningDoubles(roots[drop], pairRole, n);
}

Star x;
void generate(int i, int used) {
  if (i == 6) {
    if (!wins(7)) {
      indexOf[x] = stars.size();
      stars.push_back(x);
    }
    return;
  }
  for (int c = 0; c < 15; c++)
    if (!((incident[i] | used) >> c & 1)) {
      col[i][6] = x[i] = c;
      generate(i + 1, used | (1 << c));
    }
}
Star transform(const Star &x, const Perm &p) {
  int colors[15];
  Star y;
  for (int i = 0; i < 6; i++)
    for (int j = i + 1; j < 6; j++)
      colors[base[i][j]] = base[p[i]][p[j]];
  for (int i = 0; i < 6; i++)
    y[p[i]] = colors[x[i]];
  return y;
}
void orbits() {
  vector<bool> covered(stars.size());
  for (int i = 0; i < (int)stars.size(); i++)
    if (!covered[i]) {
      reps.push_back(i);
      for (auto &p : symmetries)
        covered.at(indexOf.at(transform(stars[i], p))) = true;
    }
}
// There must be a legal join color for which every deletion of one base
// vertex avoids a proven win. A surviving pair is only a necessary condition.
bool enforceColors = false;
int joinOptions(const Star &a, const Star &b, bool all) {
  unsigned result = 0;
  int used = 0;
  for (int i = 0; i < 6; i++) {
    if (a[i] == b[i])
      return false;
    used |= 1 << a[i] | 1 << b[i];
    col[i][6] = a[i];
    col[i][7] = b[i];
  }
  for (int choices = 32767 ^ used; choices; choices &= choices - 1) {
    col[6][7] = __builtin_ctz((unsigned)choices);
    int d = 0;
    while (d < 6 && !wins(d))
      d++;
    if (d == 6) {
      result |= 1u << col[6][7];
      if (!all)
        return result;
    }
  }
  return result;
}
// For a color occurring on one rainbow base edge, four spokes carry the
// color. It must match the remaining six exterior vertices in three pairs.
// Project all fifteen perfect matchings of those six onto the vertices
// already chosen. Negative labels stand for the as-yet unnamed vertices.
int pairId(int i, int j) {
  if (i > j)
    swap(i, j);
  return j * (j - 1) / 2 + i;
}
uint64_t edgeBit(int i, int j) { return uint64_t(1) << pairId(i, j); }
using Colors = array<array<int, 16>, 16>;
bool useTriangles = false;
unsigned long long triangleTests = 0, triangleStops = 0, completedTables = 0,
                   partitionTests = 0;
struct StartFour {
  array<int, 4> points;
  unsigned rootBits;
};
vector<StartFour> startsFour;
void prepareFour() {
  for (int a = 0; a < 6; a++)
    for (int b = a + 1; b < 6; b++)
      for (int c = b + 1; c < 6; c++)
        for (int d = c + 1; d < 6; d++) {
          StartFour f = {{a, b, c, d}, 0};
          for (int i = 0; i < 4; i++)
            if (f.points[i] < rootCount)
              f.rootBits |= 1U << i;
          if (f.rootBits)
            startsFour.push_back(f);
        }
}
struct TriangleDeck {
  array<int, 15> first;
  array<const int *, 11> roles;
  int count;
  unsigned roots;
};
bool triangleFeasible(const Star &a, const Star &b, const Star &c, unsigned ab,
                      unsigned ac, unsigned bc) {
  ++triangleTests;
  const Star *spokes[] = {&a, &b, &c};
  TriangleDeck decks[15];
  int total = 0;
  for (auto &four : startsFour) {
    auto &deck = decks[total];
    deck.first.fill(0);
    deck.count = 0;
    deck.roots = four.rootBits;
    bool triple = false;
    int e = 0;
    for (int i = 0; i < 4 && !triple; i++)
      for (int j = i + 1; j < 7; j++, e++) {
        int color = j < 4 ? base[four.points[i]][four.points[j]]
                          : (*spokes[j - 4])[four.points[i]];
        int &old = deck.first[color];
        if (old < 0) {
          triple = true;
          break;
        }
        if (old) {
          deck.roles[deck.count++] = doubleRole[old - 1][e];
          old = -1;
        } else
          old = e + 1;
      }
    if (!triple) {
      assert(e == 18);
      total++;
    }
  }
  for (unsigned p = ab; p; p &= p - 1)
    for (unsigned q = ac & ~(p & -p); q; q &= q - 1) {
      unsigned mask = bc & ~((p & -p) | (q & -q));
      for (unsigned t = mask; t; t &= t - 1) {
        int join[] = {__builtin_ctz(p), __builtin_ctz(q), __builtin_ctz(t)};
        bool wins = false;
        for (int d = 0; d < total && !wins; d++) {
          auto &deck = decks[d];
          int n = deck.count;
          bool triple = false;
          for (int i = 0; i < 3; i++) {
            int e = deck.first[join[i]];
            if (e < 0) {
              triple = true;
              break;
            }
            if (e)
              deck.roles[n++] = doubleRole[e - 1][18 + i];
          }
          if (!triple)
            wins = winningDoubles(deck.roots, deck.roles.data(), n);
        }
        if (!wins)
          return true;
      }
    }
  ++triangleStops;
  return false;
}
struct SevenDeck {
  array<int, 7> points;
  unsigned roots;
};
vector<SevenDeck> sevenDecks;
void prepareSeven() {
  for (unsigned s = 0; s < 65536; s++)
    if (__builtin_popcount(s) == 7 && (s & ((1U << rootCount) - 1))) {
      SevenDeck deck{};
      int i = 0;
      for (unsigned m = s; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        if (v < rootCount)
          deck.roots |= 1U << i;
        deck.points[i++] = v;
      }
      sevenDecks.push_back(deck);
    }
}
bool winsOnSeven(const Colors &col, const SevenDeck &deck) {
  int first[15] = {}, n = 0, e = 0;
  const int *roles[11];
  for (int i = 0; i < 7; i++)
    for (int j = i + 1; j < 7; j++, e++) {
      int &old = first[col[deck.points[i]][deck.points[j]]];
      if (old < 0)
        return false;
      if (old) {
        roles[n++] = doubleRole[old - 1][e];
        old = -1;
      } else
        old = e + 1;
    }
  return winningDoubles(deck.roots, roles, n);
}
bool partitionWins(const array<bool, 65536> &closed, unsigned root,
                   unsigned remaining, vector<unsigned> &blocks) {
  if (!remaining)
    return true;
  unsigned a = remaining & -remaining;
  for (unsigned bs = remaining ^ a; bs; bs &= bs - 1)
    for (unsigned cs = bs & (bs - 1); cs; cs &= cs - 1) {
      unsigned block = a | (bs & -bs) | (cs & -cs);
      if (closed[root | block])
        continue;
      bool open = true;
      for (unsigned old : blocks)
        if (closed[old | block]) {
          open = false;
          break;
        }
      if (!open)
        continue;
      blocks.push_back(block);
      if (partitionWins(closed, root, remaining ^ block, blocks))
        return true;
      blocks.pop_back();
    }
  return false;
}
// A completed coloring that still lacks a seven-point certificate is small
// enough to test directly. Five triples work precisely when every union of
// two blocks (including the singleton as a block) has a crossing edge.
bool lacksPartition(const vector<int> &ids, const array<uint64_t, 15> &rows) {
  ++completedTables;
  Colors colors;
  for (auto &row : colors)
    row.fill(-1);
  auto put = [&](int i, int j, int c) {
    assert(colors[i][j] == -1);
    colors[i][j] = colors[j][i] = c;
  };
  for (int i = 0; i < 6; i++)
    for (int j = i + 1; j < 6; j++)
      put(i, j, base[i][j]);
  for (int s = 0; s < 10; s++)
    for (int i = 0; i < 6; i++)
      put(i, s + 6, stars[ids[s]][i]);
  for (int c = 0; c < 15; c++)
    for (int i = 0; i < 10; i++)
      for (int j = 0; j < i; j++)
        if (rows[c] & edgeBit(i, j))
          put(i + 6, j + 6, c);
  for (int i = 0; i < 16; i++) {
    unsigned used = 0;
    for (int j = 0; j < 16; j++)
      if (i != j) {
        int c = colors[i][j];
        assert(c >= 0 && c < 15);
        used |= 1u << c;
      }
    assert(used == 32767);
  }
  for (auto &deck : sevenDecks)
    if (winsOnSeven(colors, deck))
      return false;
  ++partitionTests;
  array<bool, 65536> closed{};
  for (int c = 0; c < 15; c++) {
    vector<unsigned> edges;
    for (int i = 0; i < 16; i++)
      for (int j = i + 1; j < 16; j++)
        if (colors[i][j] == c)
          edges.push_back(1U << i | 1U << j);
    assert(edges.size() == 8);
    for (int a = 0; a < 8; a++)
      for (int b = a + 1; b < 8; b++) {
        closed[edges[a] | edges[b]] = true;
        for (int d = b + 1; d < 8; d++)
          closed[edges[a] | edges[b] | edges[d]] = true;
      }
  }
  for (int i = 0; i < rootCount; i++) {
    vector<unsigned> blocks;
    if (partitionWins(closed, 1U << i, 65535U ^ (1U << i), blocks))
      return false;
  }
  puts("Completed coloring with no five-triple layout for the selected roots:");
  for (int i = 0; i < 16; i++) {
    for (int j = i + 1; j < 16; j++)
      printf(" %d", colors[i][j]);
    puts("");
  }
  return true;
}
array<vector<uint64_t>, 1024> projections;
void pairSix(vector<int> vertices, uint64_t present, vector<uint64_t> &out) {
  if (vertices.empty()) {
    out.push_back(present);
    return;
  }
  int a = vertices.front();
  for (unsigned j = 1; j < vertices.size(); j++) {
    int b = vertices[j];
    auto rest = vertices;
    rest.erase(rest.begin() + j);
    rest.erase(rest.begin());
    pairSix(rest, present | ((a >= 0 && b >= 0) ? edgeBit(a, b) : 0), out);
  }
}
void projectionTables() {
  for (unsigned m = 0; m < 1024; m++)
    if (__builtin_popcount(m) <= 6) {
      vector<int> v;
      for (unsigned b = m; b; b &= b - 1)
        v.push_back(__builtin_ctz(b));
      while (v.size() < 6)
        v.push_back(-1 - int(v.size()));
      auto &rows = projections[m];
      pairSix(v, 0, rows);
      sort(rows.begin(), rows.end());
      rows.erase(unique(rows.begin(), rows.end()), rows.end());
      assert(!rows.empty() && rows.size() <= 15);
    }
}
using Families = array<vector<uint64_t>, 15>;
// Each resource is either a selected exterior edge or one of the fifteen
// colors. Choose one projected matching per color, covering each edge once.
bool disjointRows(const Families &rows, uint64_t needed, const vector<int> &ids,
                  array<uint64_t, 15> &assignment) {
  if (!needed)
    return ids.size() != 10 || !useTriangles || lacksPartition(ids, assignment);
  int counts[60] = {};
  vector<uint64_t> usable;
  for (int c = 0; c < 15; c++)
    if (needed >> (45 + c) & 1) {
      for (uint64_t row : rows[c])
        if ((row & needed) == row) {
          usable.push_back(row);
          for (uint64_t b = row; b; b &= b - 1)
            counts[__builtin_ctzll(b)]++;
        }
    }
  int best = -1;
  for (uint64_t b = needed; b; b &= b - 1) {
    int i = __builtin_ctzll(b);
    if (!counts[i])
      return false;
    if (best < 0 || counts[i] < counts[best])
      best = i;
  }
  for (uint64_t row : usable)
    if (row >> best & 1) {
      int c = __builtin_ctzll(row >> 45);
      assignment[c] = row & ((uint64_t(1) << 45) - 1);
      if (disjointRows(rows, needed ^ row, ids, assignment))
        return true;
    }
  return false;
}
vector<unsigned> spokeColors;
struct Lookup {
  int row;
  int forward;
  int inverse;
};
vector<Lookup> lookup;
vector<vector<int>> action;
vector<vector<uint16_t>> joinRows, paletteMap;
int pairOptions(int a, int b) {
  auto &l = lookup[a];
  return paletteMap[l.forward][joinRows[l.row][action[l.inverse][b]]];
}
bool canColor(const vector<int> &chosen) {
  const int m = chosen.size();
  uint64_t allowed[15] = {};
  int incidentSingles[10] = {};
  for (int i = 0; i < m; i++)
    for (int j = 0; j < i; j++) {
      unsigned opt = pairOptions(chosen[i], chosen[j]);
      if (!opt)
        return false;
      if ((opt & (opt - 1)) == 0) {
        if ((incidentSingles[i] | incidentSingles[j]) & opt)
          return false;
        incidentSingles[i] |= opt;
        incidentSingles[j] |= opt;
      }
      for (unsigned b = opt; b; b &= b - 1)
        allowed[__builtin_ctz(b)] |= edgeBit(i, j);
    }
  if (useTriangles && m >= 3) {
    int z = chosen.back();
    for (int i = 0; i < m - 1; i++)
      for (int j = 0; j < i; j++) {
        int x = chosen[i], y = chosen[j];
        if (!triangleFeasible(stars[x], stars[y], stars[z], pairOptions(x, y),
                              pairOptions(x, z), pairOptions(y, z)))
          return false;
      }
  }
  if (m < 4)
    return true;
  Families rows;
  const uint64_t demandedEdges = (uint64_t(1) << (m * (m - 1) / 2)) - 1;
  uint64_t covered = 0;
  for (int c = 0; c < 15; c++) {
    unsigned free = 0;
    for (int i = 0; i < m; i++)
      if (!(spokeColors[chosen[i]] >> c & 1))
        free |= 1u << i;
    for (auto row : projections[free])
      if ((row & allowed[c]) == row) {
        rows[c].push_back(row | (uint64_t(1) << (45 + c)));
        covered |= row;
      }
    if (rows[c].empty())
      return false;
  }
  if (covered != demandedEdges)
    return false;
  array<uint64_t, 15> assignment{};
  return disjointRows(rows, demandedEdges | (uint64_t(32767) << 45), chosen,
                      assignment);
}

using Bits = vector<uint64_t>;
vector<Bits> graph, cells;
vector<int> selected;
unsigned long long nodes = 0;
void setBit(Bits &bits, int i) { bits[i / 64] |= uint64_t(1) << (i % 64); }

// Compute distinct representative rows once. Only permutations that preserve
// the set of allowed base singletons transform on the compatibility graph.
void build() {
  const size_t n = stars.size(), width = (n + 63) / 64;
  graph.assign(n, Bits(width));
  cells.assign(90, Bits(width));
  action.assign(symmetries.size(), vector<int>(n));
  vector<int> inverse(symmetries.size());
  if (enforceColors) {
    projectionTables();
    paletteMap.assign(symmetries.size(), vector<uint16_t>(32768));
    for (unsigned a = 0; a < symmetries.size(); a++) {
      Perm q;
      const Perm &p = symmetries[a];
      int cm[15];
      for (int i = 0; i < 6; i++) {
        q[p[i]] = i;
        for (int j = i + 1; j < 6; j++)
          cm[base[i][j]] = base[p[i]][p[j]];
      }
      inverse[a] =
          find(symmetries.begin(), symmetries.end(), q) - symmetries.begin();
      assert(inverse[a] < int(symmetries.size()));
      for (unsigned b = 1; b < 32768; b++)
        paletteMap[a][b] =
            paletteMap[a][b & (b - 1)] | (1u << cm[__builtin_ctz(b)]);
    }
    lookup.resize(n);
    spokeColors.resize(n);
    for (unsigned i = 0; i < n; i++)
      for (int c : stars[i])
        spokeColors[i] |= 1u << c;
  }
  for (unsigned j = 0; j < n; j++) {
    for (int t = 0; t < 6; t++)
      setBit(cells[15 * t + stars[j][t]], j);
    for (unsigned a = 0; a < symmetries.size(); a++)
      action[a][j] = indexOf.at(transform(stars[j], symmetries[a]));
  }
  vector<bool> seen(n);
  for (int r : reps) {
    vector<int> neighbors;
    if (enforceColors)
      joinRows.emplace_back(n);
    for (unsigned j = 0; j < n; j++) {
      int opt = joinOptions(stars[r], stars[j], enforceColors);
      if (enforceColors)
        joinRows.back()[j] = opt;
      if (opt)
        neighbors.push_back(j);
    }
    for (auto &image : action)
      if (!seen[image[r]]) {
        auto &row = graph[image[r]];
        for (int j : neighbors)
          setBit(row, image[j]);
        if (enforceColors) {
          int id = &image - &action[0];
          lookup[image[r]] = {int(joinRows.size()) - 1, id, inverse[id]};
        }
        seen[image[r]] = true;
      }
  }
  assert(find(seen.begin(), seen.end(), false) == seen.end());
  if (enforceColors) {
    for (size_t j = 0; j < n; j += 1 + n / 600) {
      size_t b = (j * 1777 + 37) % n;
      assert(pairOptions(j, b) == joinOptions(stars[j], stars[b], true));
      assert(pairOptions(j, b) == pairOptions(b, j));
    }
  }
}
// Drop stars whose edges to the selected centers cannot have distinct
// colors. A color already forced between selected centers is unavailable at
// either endpoint. This is only a necessary condition on a future star.
void filterPool(Bits &pool) {
  const int n = selected.size();
  if (n < 3)
    return;
  unsigned taken[10] = {};
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++) {
      unsigned opt = pairOptions(selected[i], selected[j]);
      if ((opt & (opt - 1)) == 0) {
        taken[i] |= opt;
        taken[j] |= opt;
      }
    }
  for (unsigned w = 0; w < pool.size(); w++)
    for (uint64_t b = pool[w]; b; b &= b - 1) {
      int star = 64 * w + __builtin_ctzll(b);
      unsigned singles = 0, palette = 0;
      bool ok = true;
      for (int i = 0; i < n; i++) {
        unsigned opt = pairOptions(selected[i], star) & ~taken[i];
        if (!opt) {
          ok = false;
          break;
        }
        palette |= opt;
        if ((opt & (opt - 1)) == 0) {
          if (singles & opt) {
            ok = false;
            break;
          }
          singles |= opt;
        }
      }
      if (!ok || __builtin_popcount(palette) < n)
        pool[w] &= ~(b & -b);
    }
}
using Need = array<unsigned, 6>;
// Branch on an uncovered (base vertex,color) with the fewest candidates.
// Intersecting neighborhoods enforces compatibility with all selected stars.
bool search(const Bits &pool, Need need) {
  nodes++;
  int bestCount = stars.size() + 1, bestCell = -1;
  for (int i = 0; i < 6; i++)
    for (unsigned m = need[i]; m; m &= m - 1) {
      int j = 15 * i + __builtin_ctz(m), count = 0;
      for (unsigned w = 0; w < pool.size() && count < bestCount; w++)
        count += __builtin_popcountll(pool[w] & cells[j][w]);
      if (!count)
        return false;
      if (count < bestCount) {
        bestCount = count;
        bestCell = j;
      }
    }
  if (bestCell < 0) {
    assert(selected.size() == 10);
    return true;
  }
  for (unsigned u = 0; u < pool.size(); u++)
    for (uint64_t m = pool[u] & cells[bestCell][u]; m; m &= m - 1) {
      int j = 64 * u + __builtin_ctzll(m);
      Need next = need;
      for (int i = 0; i < 6; i++) {
        unsigned b = 1u << stars[j][i];
        assert(next[i] & b);
        next[i] ^= b;
      }
      selected.push_back(j);
      if (enforceColors && !canColor(selected)) {
        selected.pop_back();
        continue;
      }
      Bits choices = pool;
      for (unsigned w = 0; w < pool.size(); w++)
        choices[w] &= graph[j][w];
      if (enforceColors)
        filterPool(choices);
      if (search(choices, next))
        return true;
      selected.pop_back();
    }
  return false;
}
int runSearch(int first, int stride) {
  if (useTriangles) {
    prepareFour();
    prepareSeven();
  }
  build();
  int starts = 0;
  for (int i = first; i < int(reps.size()); i += stride) {
    ++starts;
    int r = reps[i];
    Need need;
    for (int i = 0; i < 6; i++)
      need[i] = 32767U ^ incident[i] ^ (1U << stars[r][i]);
    selected = {r};
    Bits pool = graph[r];
    if (enforceColors)
      for (unsigned j = 0; j < stars.size(); j++)
        if (lookup[j].row < i)
          pool[j / 64] &= ~(uint64_t(1) << (j % 64));
    if (search(pool, need)) {
      printf("compatible cover after %llu nodes", nodes);
      for (int s : selected) {
        printf(" [");
        for (auto c : stars[s])
          printf(" %d", c);
        printf(" ]");
      }
      puts("");
      return 1;
    }
  }
  if (useTriangles)
    printf("triangle tests %llu, excluded %llu; complete colored tables %llu, "
           "direct partition tests %llu\n",
           triangleTests, triangleStops, completedTables, partitionTests);
  printf("excluded %d orbit starts (shard %d/%d)\n", starts, first, stride);
  printf("no compatible cover; %llu search nodes\n", nodes);
  return 0;
}
bool parseIndex(const char *word, int &value) {
  const char *end = word + std::strlen(word);
  auto parsed = std::from_chars(word, end, value);
  return parsed.ec == std::errc() && parsed.ptr == end && value >= 0;
}
int main(int argc, char **argv) {
  if (argc < 2 || argc > 5 || std::string(argv[1]).size() != 1 ||
      argv[1][0] < '1' || argv[1][0] > '6') {
    fprintf(
        stderr,
        "Usage: %s ROOT_COUNT [counts|cover|colors|triangles] [shard stride]\n",
        argv[0]);
    return 2;
  }
  rootCount = argv[1][0] - '0';
  initialize();
  generate(0, 0);
  orbits();
  printf("%d roots, %zu eligible stars, %zu orbits\n", rootCount, stars.size(),
         reps.size());
  fflush(stdout);
  if (argc > 2 &&
      (std::string(argv[2]) == "cover" || std::string(argv[2]) == "colors" ||
       std::string(argv[2]) == "triangles")) {
    useTriangles = std::string(argv[2]) == "triangles";
    enforceColors = useTriangles || std::string(argv[2]) == "colors";
    int shard = 0, stride = 1;
    if ((argc > 3 && !parseIndex(argv[3], shard)) ||
        (argc > 4 && !parseIndex(argv[4], stride)))
      return 2;
    if (stride < 1 || stride > 1000000 || shard >= stride ||
        shard >= int(reps.size()))
      return 2;
    return runSearch(shard, stride);
  }
  if (argc > 3 || (argc == 3 && std::string(argv[2]) != "counts"))
    return 2;
  return 0;
}
