#include <algorithm>
#include <array>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <vector>
using namespace std;

using Row = array<unsigned, 8>;
using Fixed = array<Row, 3>;
using Bits = unsigned __int128;
using Word = uint32_t;
constexpr int windows = 4;
using Scores = array<Bits, windows>;
constexpr Bits full = ~Bits(0);
using Placement = array<int, 6>;
int bit(unsigned v) { return __builtin_ctz(v); }
unsigned edge(int x, int y) { return (1u << x) | (1u << y); }
int reflect(int x) { return x < 4 ? x : x ^ 1; }
unsigned reflectSet(unsigned t) {
  unsigned out = t & 15;
  return out | ((t & 0x5550u) << 1) | ((t & 0xaaa0u) >> 1);
}
int vertex(int ring, int phase) { return 4 + 2 * ring + phase; }
template <class F> void closedCuts(const Row &row, F visit) {
  for (int i = 0; i < 8; ++i)
    for (int j = 0; j < i; ++j) {
      auto x = row[i] | row[j];
      visit(x);
      for (int k = 0; k < j; ++k)
        visit(x | row[k]);
    }
}
bool validRow(const Row &row) {
  unsigned used = 0;
  for (unsigned e : row) {
    if (__builtin_popcount(e) != 2 || (e & used))
      return false;
    used |= e;
  }
  return used == 65535;
}

struct Layouts {
  array<Scores, 65536> loses{};
  Layouts(const Fixed &fixed, int singleton) {
    array<bool, 65536> bad{};
    for (auto &r : fixed)
      closedCuts(r, [&](unsigned c) { bad[c] = true; });
    array<int, 15> points{};
    int n = 0;
    for (int v = 0; v < 16; ++v)
      if (v != singleton)
        points[n++] = v;
    mt19937 rng(190407);
    for (int k = 0; k < 128 * windows;) {
      shuffle(points.begin(), points.end(), rng);
      array<unsigned, 6> b{1u << singleton};
      for (int t = 0; t < 15; ++t)
        b[1 + t / 3] |= 1u << points[t];
      bool ok = true;
      for (int i = 1; i < 6; ++i)
        for (int j = 0; j < i; ++j)
          if (bad[b[i] | b[j]])
            ok = false;
      if (!ok)
        continue;
      for (int i = 1; i < 6; ++i)
        for (int j = 0; j < i; ++j) {
          auto u = b[i] | b[j];
          auto tag = Bits(1) << (k % 128);
          loses[u][k / 128] |= tag;
          loses[reflectSet(u)][k / 128] |= tag;
        }
      ++k;
    }
  }
  Scores wins(const Row &row) const {
    Scores passed;
    passed.fill(full);
    closedCuts(row, [&](unsigned c) {
      for (int w = 0; w < windows; ++w)
        passed[w] &= ~loses[c][w];
    });
    return passed;
  }
};
struct Bundle {
  Word mask;
  array<vector<Scores>, 3> variants;
  Scores common;
};
using Table = array<array<vector<Bundle>, 6>, 6>;

Table makeTable(const Fixed &fixed, const Layouts &layouts) {
  bool taken[16][16] = {};
  for (auto &row : fixed) {
    assert(validRow(row));
    for (auto e : row) {
      int a = bit(e), b = bit(e ^ (1u << a));
      assert(!taken[a][b]);
      taken[a][b] = taken[b][a] = true;
    }
  }
  int orbit[16][16], count = 0;
  for (auto &row : orbit)
    fill(begin(row), end(row), -1);
  for (int u = 4; u < 16; ++u)
    for (int v = u + 1; v < 16; ++v) {
      if (taken[u][v] || orbit[u][v] >= 0)
        continue;
      int x = reflect(u), y = reflect(v);
      assert(!taken[x][y] && x != v);
      orbit[u][v] = orbit[v][u] = orbit[x][y] = orbit[y][x] = count++;
    }
  assert(count == 24);
  Table opts;
  for (int r = 0; r < 6; ++r)
    for (int s = 0; s < 6; ++s)
      if (s != r) {
        vector<int> cyc;
        for (int t = 0; t < 6; ++t)
          if (t != r && t != s)
            cyc.push_back(t);
        map<Word, Bundle> seen;
        do {
          // One direction for each of the three undirected cycles.
          if (cyc[1] > cyc[3])
            continue;
          for (int signs = 0; signs < 16; ++signs) {
            Row row{};
            Word mask = 0;
            for (int t = 0; t < 4; ++t) {
              int j = (t + 1) % 4;
              int x = vertex(cyc[t], (signs >> t) & 1),
                  y = vertex(cyc[j], 1 ^ ((signs >> j) & 1));
              if (orbit[x][y] < 0)
                break;
              row[4 + t] = edge(x, y);
              mask |= Word(1) << orbit[x][y];
            }
            if (__builtin_popcount(mask) != 4)
              continue;
            auto &bundle = seen[mask];
            bundle.mask = mask;
            row[0] = edge(3, vertex(r, 0));
            for (int a = 0; a < 3; ++a)
              for (int phase = 0; phase < 2; ++phase) {
                row[1] = edge(a, vertex(r, 1));
                row[2] = edge((a + 1) % 3, vertex(s, phase));
                row[3] = edge((a + 2) % 3, vertex(s, 1 ^ phase));
                assert(validRow(row));
                bundle.variants[a].push_back(layouts.wins(row));
              }
          }
        } while (next_permutation(cyc.begin() + 1, cyc.end()));
        for (auto &it : seen) {
          auto &bundle = it.second;
          bundle.common.fill(full);
          for (auto &variants : bundle.variants) {
            assert(variants.size() == 4);
            for (auto &val : variants)
              for (int w = 0; w < windows; ++w)
                bundle.common[w] &= val[w];
          }
          opts[r][s].push_back(move(bundle));
        }
      }
  return opts;
}

struct Stats {
  uint64_t covers = 0, models = 0, split = 0, leaves = 0;
};
using Deck = array<const Bundle *, 6>;
bool witness(const Scores &a) {
  for (Bits x : a)
    if (x)
      return true;
  return false;
}
Scores both(Scores a, const Scores &b) {
  for (int w = 0; w < windows; ++w)
    a[w] &= b[w];
  return a;
}
bool individual(int i, const Deck &bs, const Placement &mate,
                const array<Scores, 7> &suffix, Scores passed, Stats &stats) {
  if (witness(both(passed, suffix[i])))
    return true;
  if (i == 6) {
    ++stats.leaves;
    return false;
  }
  for (auto &v : bs[i]->variants[mate[i]])
    if (!individual(i + 1, bs, mate, suffix, both(passed, v), stats))
      return false;
  return true;
}
bool variants(const Deck &bs, const vector<Placement> &mates, Stats &stats) {
  ++stats.covers;
  stats.models += mates.size() * 4096;
  Scores common;
  common.fill(full);
  for (auto b : bs)
    common = both(common, b->common);
  if (witness(common))
    return true;
  ++stats.split;
  for (auto &mate : mates) {
    array<Scores, 7> suffix;
    suffix[6].fill(full);
    for (int i = 5; i >= 0; --i) {
      suffix[i] = suffix[i + 1];
      for (auto &v : bs[i]->variants[mate[i]])
        suffix[i] = both(suffix[i], v);
    }
    Scores all;
    all.fill(full);
    if (!individual(0, bs, mate, suffix, all, stats))
      return false;
  }
  return true;
}

bool extend(int i, Word used, const Placement &perm, const Table &t,
            const vector<Placement> &mates, Deck &deck, Stats &st) {
  if (i == 6) {
    assert(used == 0xffffffu);
    return variants(deck, mates, st);
  }
  for (auto &b : t[i][perm[i]])
    if (!(b.mask & used)) {
      deck[i] = &b;
      if (!extend(i + 1, used | b.mask, perm, t, mates, deck, st))
        return false;
    }
  return true;
}
vector<Placement> mateChoices(const Placement &perm) {
  vector<Placement> choices;
  for (int z = 0; z < 729; ++z) {
    Placement a;
    int k = z;
    for (int &v : a) {
      v = k % 3;
      k /= 3;
    }
    bool ok = true;
    for (int r = 0; r < 6; ++r)
      if (a[r] != a[perm[r]])
        ok = false;
    if (ok)
      choices.push_back(a);
  }
  return choices;
}
bool parse(const char *s, int &out) {
  string v(s);
  auto r = from_chars(v.data(), v.data() + v.size(), out);
  return r.ec == errc{} && r.ptr == v.data() + v.size() && out >= 0;
}
int main(int argc, char **argv) {
  int frame, root;
  if (argc != 4 || !parse(argv[2], frame) || !parse(argv[3], root) ||
      (root != 3 && root != 4))
    return 2;
  ifstream file(argv[1]);
  Fixed f{};
  for (int i = 0; i <= frame; ++i) {
    for (int c = 0; c < 3; ++c) {
      f[c][0] = edge(3, c);
      f[c][1] = edge((c + 1) % 3, (c + 2) % 3);
      for (int j = 2; j < 8; ++j)
        if (!(file >> f[c][j]))
          return 2;
    }
  }
  Layouts layouts(f, root);
  auto t = makeTable(f, layouts);
  Stats st;
  Placement p{0, 1, 2, 3, 4, 5};
  int perms = 0;
  Deck d;
  do {
    bool ok = true;
    for (int i = 0; i < 6; ++i)
      if (p[i] == i)
        ok = false;
    if (!ok)
      continue;
    ++perms;
    if (!extend(0, 0, p, t, mateChoices(p), d, st)) {
      cerr << "Unresolved configuration for frame " << frame << " singleton "
           << root << "\n";
      return 1;
    }
  } while (next_permutation(p.begin(), p.end()));
  assert(perms == 265);
  cout << "frame " << frame << ", singleton " << root << ", derangements "
       << perms << ", orbit covers " << st.covers << ", labeled models "
       << st.models << ", covers requiring alternatives " << st.split
       << ", uncovered variants " << st.leaves << endl;
}
