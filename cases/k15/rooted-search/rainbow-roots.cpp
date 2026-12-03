// For a rainbow six on vertices 0,...,5, seek a winning singleton among
// the first rootCount base vertices. An exterior star uses six distinct colors.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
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
  for (unsigned rs = roots[drop]; rs; rs &= rs - 1) {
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
bool compatible(const Star &a, const Star &b) {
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
    if (d == 6)
      return true;
  }
  return false;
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
  vector<vector<int>> action(symmetries.size(), vector<int>(n));
  for (unsigned j = 0; j < n; j++) {
    for (int t = 0; t < 6; t++)
      setBit(cells[15 * t + stars[j][t]], j);
    for (unsigned a = 0; a < symmetries.size(); a++)
      action[a][j] = indexOf.at(transform(stars[j], symmetries[a]));
  }
  vector<bool> seen(n);
  for (int r : reps) {
    vector<int> neighbors;
    for (unsigned j = 0; j < n; j++)
      if (compatible(stars[r], stars[j]))
        neighbors.push_back(j);
    for (auto &image : action)
      if (!seen[image[r]]) {
        auto &row = graph[image[r]];
        for (int j : neighbors)
          setBit(row, image[j]);
        seen[image[r]] = true;
      }
  }
  assert(find(seen.begin(), seen.end(), false) == seen.end());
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
      Bits choices = pool;
      for (unsigned w = 0; w < pool.size(); w++)
        choices[w] &= graph[j][w];
      selected.push_back(j);
      if (search(choices, next))
        return true;
      selected.pop_back();
    }
  return false;
}
int runSearch() {
  build();
  for (int r : reps) {
    Need need;
    for (int i = 0; i < 6; i++)
      need[i] = 32767U ^ incident[i] ^ (1U << stars[r][i]);
    selected = {r};
    if (search(graph[r], need)) {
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
  printf("no compatible cover; %llu search nodes\n", nodes);
  return 0;
}
int main(int argc, char **argv) {
  if (argc < 2 || argc > 3 || std::string(argv[1]).size() != 1 ||
      argv[1][0] < '1' || argv[1][0] > '6') {
    fprintf(stderr, "Usage: %s ROOT_COUNT [counts|cover]\n", argv[0]);
    return 2;
  }
  rootCount = argv[1][0] - '0';
  initialize();
  generate(0, 0);
  orbits();
  printf("%d roots, %zu eligible stars, %zu orbits\n", rootCount, stars.size(),
         reps.size());
  fflush(stdout);
  if (argc > 2 && std::string(argv[2]) == "cover")
    return runSearch();
  if (argc > 2 && std::string(argv[2]) != "counts")
    return 2;
  return 0;
}
