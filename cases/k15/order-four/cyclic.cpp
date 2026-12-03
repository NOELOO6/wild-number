#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using Mask = uint64_t;
using Count = unsigned __int128;
string decimal(Count v) {
  if (!v)
    return "0";
  string s;
  while (v) {
    s.push_back(char('0' + v % 10));
    v /= 10;
  }
  reverse(s.begin(), s.end());
  return s;
}
using Row = array<unsigned, 8>;
int first(unsigned x) { return __builtin_ctz(x); }
int lowest(Mask x) { return __builtin_ctzll(x); }
unsigned edge(int a, int b) { return (1u << a) | (1u << b); }
using Images = array<int, 16>;
struct Motion {
  vector<Images> actions;
  vector<array<unsigned, 65536>> images;
  array<int, 65536> orbit{};
  vector<vector<int>> vertexOrbits;
  vector<unsigned> stabilizers;
  int orbits = 0;
  vector<int> roots;
  explicit Motion(const string &shape) {
    if (shape.empty())
      abort();
    if (shape[0] == 'V')
      klein(shape);
    else
      cyclic(shape);
    images.resize(actions.size());
    orbit.fill(-1);
    for (size_t h = 0; h < actions.size(); ++h)
      for (unsigned t = 1; t < 65536; ++t)
        images[h][t] = images[h][t & (t - 1)] | (1u << actions[h][first(t)]);
    for (int a = 0; a < 16; ++a)
      for (int b = a + 1; b < 16; ++b) {
        unsigned e = edge(a, b);
        if (orbit[e] >= 0)
          continue;
        for (auto &img : images)
          orbit[img[e]] = orbits;
        ++orbits;
      }
    assert(orbits < 64);
    unsigned used = 0;
    for (int v = 0; v < 16; ++v)
      if (!(used & (1u << v))) {
        unsigned stab = 0;
        vector<int> pts;
        for (size_t h = 0; h < actions.size(); ++h) {
          int u = actions[h][v];
          if (u == v)
            stab |= 1u << h;
          if (!(used & (1u << u))) {
            pts.push_back(u);
            used |= 1u << u;
          }
        }
        if (find(stabilizers.begin(), stabilizers.end(), stab) ==
            stabilizers.end())
          roots.push_back(v);
        stabilizers.push_back(stab);
        vertexOrbits.push_back(pts);
      }
  }
  void cyclic(const string &shape) {
    Images step;
    int n = 0, ord = 1;
    for (char c : shape) {
      int k = c - '0';
      if ((k != 1 && k != 2 && k != 4 && k != 8) || n + k > 16)
        abort();
      ord = max(ord, k);
      for (int i = 0; i < k; ++i)
        step[n + i] = n + (i + 1) % k;
      n += k;
    }
    if (n != 16)
      abort();
    Images power;
    iota(power.begin(), power.end(), 0);
    for (int h = 0; h < ord; ++h) {
      actions.push_back(power);
      for (int &v : power)
        v = step[v];
    }
  }
  void klein(const string &shape) {
    if (shape.size() != 6)
      abort();
    array<int, 5> n;
    for (int i = 0; i < 5; ++i) {
      n[i] = shape[i + 1] - '0';
      if (n[i] < 0 || n[i] > 8)
        abort();
    }
    if (n[0] + 2 * (n[1] + n[2] + n[3]) + 4 * n[4] != 16 || n[4] == 0)
      abort();
    for (int h = 0; h < 4; ++h) {
      Images perm;
      int p = 0;
      for (int i = 0; i < n[4]; ++i, p += 4)
        for (int j = 0; j < 4; ++j)
          perm[p + j] = p + (j ^ h);
      for (int stabilizer = 1; stabilizer <= 3; ++stabilizer)
        for (int i = 0; i < n[stabilizer]; ++i, p += 2)
          for (int j = 0; j < 2; ++j)
            perm[p + j] = p + (j ^ (h != 0 && h != stabilizer));
      for (int i = 0; i < n[0]; ++i, ++p)
        perm[p] = p;
      actions.push_back(perm);
    }
  }
};

struct Bundle {
  Mask occupied;
  int length;
  vector<Row> variants;
};
struct Catalogue {
  const Motion &m;
  unordered_map<Mask, int> indices;
  vector<Bundle> bundles;
  uint64_t matchings = 0, canonical = 0;
  explicit Catalogue(const Motion &g) : m(g) {
    Row r;
    next(65535, 0, r);
  }
  void next(unsigned available, int k, Row &row) {
    if (!available) {
      record(row);
      return;
    }
    int a = first(available);
    auto rest = available ^ (1u << a);
    for (unsigned bs = rest; bs; bs &= bs - 1) {
      auto e = edge(a, first(bs));
      row.at(k) = e;
      next(available ^ e, k + 1, row);
    }
  }
  void record(const Row &original) {
    ++matchings;
    Row start = original;
    sort(start.begin(), start.end());
    int stabilizer = 0;
    Row opp;
    for (auto &image : m.images) {
      for (int j = 0; j < 8; ++j)
        opp[j] = image[start[j]];
      sort(opp.begin(), opp.end());
      if (opp < start)
        return;
      if (opp == start) {
        ++stabilizer;
        continue;
      }
      for (int i = 0, j = 0; i < 8 && j < 8;)
        if (start[i] == opp[j])
          return;
        else if (start[i] < opp[j])
          ++i;
        else
          ++j;
    }
    int length = int(m.images.size()) / stabilizer;
    ++canonical;
    Mask used = 0;
    for (unsigned e : start)
      used |= Mask(1) << m.orbit[e];
    auto [it, inserted] = indices.try_emplace(used, bundles.size());
    if (inserted)
      bundles.push_back({used, length, {}});
    auto &entry = bundles[it->second];
    assert(length == entry.length);
    entry.variants.push_back(start);
  }
};
struct CoverCount {
  const Catalogue &cat;
  vector<vector<int>> at;
  unordered_map<Mask, pair<Count, Count>> seen;
  explicit CoverCount(const Catalogue &c) : cat(c), at(c.m.orbits) {
    for (unsigned i = 0; i < c.bundles.size(); ++i)
      for (Mask x = c.bundles[i].occupied; x; x &= x - 1)
        at[lowest(x)].push_back(i);
  }
  pair<Count, Count> count(Mask remaining) {
    if (!remaining)
      return {1, 1};
    auto it = seen.find(remaining);
    if (it != seen.end())
      return it->second;
    int pivot = -1;
    for (Mask x = remaining; x; x &= x - 1) {
      int k = lowest(x);
      if (pivot < 0 || at[k].size() < at[pivot].size())
        pivot = k;
    }
    Count covers = 0, models = 0;
    for (auto j : at[pivot]) {
      auto &b = cat.bundles[j];
      if ((b.occupied & remaining) != b.occupied)
        continue;
      auto [n, v] = count(remaining ^ b.occupied);
      covers += n;
      models += b.variants.size() * v;
    }
    return seen.emplace(remaining, make_pair(covers, models)).first->second;
  }
};

struct Centralizer {
  const Motion &g;
  int root, anchor;
  vector<array<Mask, 64>> maps;
  Centralizer(const Motion &a, int v, int edgeOrbit)
      : g(a), root(v), anchor(edgeOrbit) {
    Images p;
    perms(0, 0, p);
  }
  void perms(size_t i, unsigned used, Images &p) {
    if (i == g.vertexOrbits.size()) {
      if (p[root] != root)
        return;
      array<Mask, 64> map{};
      for (int a = 0; a < 16; ++a)
        for (int b = 0; b < a; ++b) {
          int u = g.orbit[edge(a, b)], v = g.orbit[edge(p[a], p[b])];
          if (map[u])
            assert(map[u] == (Mask(1) << v));
          else
            map[u] = Mask(1) << v;
        }
      if (map[anchor] == (Mask(1) << anchor))
        maps.push_back(map);
      return;
    }
    int source = g.vertexOrbits[i][0];
    for (size_t j = 0; j < g.vertexOrbits.size(); ++j)
      if (!(used >> j & 1) && g.stabilizers[j] == g.stabilizers[i])
        for (int dest : g.vertexOrbits[j]) {
          for (auto &h : g.actions)
            p[h[source]] = h[dest];
          perms(i + 1, used | (1u << j), p);
        }
  }
  vector<pair<int, int>> heads(const Catalogue &c,
                               const vector<int> &pool) const {
    unordered_set<Mask> seen;
    vector<pair<int, int>> reps;
    for (int id : pool) {
      auto &b = c.bundles[id];
      if (seen.count(b.occupied))
        continue;
      auto before = seen.size();
      for (auto &t : maps) {
        Mask x = 0;
        for (Mask k = b.occupied; k; k &= k - 1)
          x |= t[lowest(k)];
        auto it = c.indices.find(x);
        assert(it != c.indices.end());
        assert(c.bundles[it->second].variants.size() == b.variants.size());
        seen.insert(x);
      }
      reps.emplace_back(id, seen.size() - before);
    }
    assert(seen.size() == pool.size());
    return reps;
  }
};
using Bits = unsigned __int128;
constexpr int windows = 4;
using Scores = array<Bits, windows>;
Scores ones() {
  Scores s;
  s.fill(~Bits(0));
  return s;
}
Scores meet(Scores x, const Scores &y) {
  for (int i = 0; i < windows; ++i)
    x[i] &= y[i];
  return x;
}
bool common(const Scores &x) {
  for (auto v : x)
    if (v)
      return true;
  return false;
}

template <class F> void closed(const Row &row, F visit) {
  for (int i = 1; i < 8; ++i)
    for (int j = 0; j < i; ++j) {
      auto u = row[i] | row[j];
      visit(u);
      for (int k = 0; k < j; ++k)
        visit(u | row[k]);
    }
}
struct ScoresFor {
  Scores all;
  vector<Scores> variants;
};
struct Layouts {
  vector<ScoresFor> byBundle;
  Layouts(const Catalogue &c, int root) {
    vector<Scores> bad(65536);
    mt19937 rng(440981);
    array<int, 15> pts{};
    int n = 0;
    for (int j = 0; j < 16; ++j)
      if (j != root)
        pts[n++] = j;
    for (int i = 0; i < 128 * windows; ++i) {
      shuffle(pts.begin(), pts.end(), rng);
      array<unsigned, 6> blocks{1u << root};
      for (int k = 0; k < 15; ++k)
        blocks[1 + k / 3] |= 1u << pts[k];
      for (int k = 1; k < 6; ++k)
        for (int j = 0; j < k; ++j) {
          auto x = blocks[k] | blocks[j];
          for (auto &image : c.m.images)
            bad[image[x]][i / 128] |= Bits(1) << (i % 128);
        }
    }
    for (auto &b : c.bundles) {
      ScoresFor ws{ones(), {}};
      for (auto &row : b.variants) {
        auto good = ones();
        closed(row, [&](unsigned x) {
          for (int w = 0; w < windows; ++w)
            good[w] &= ~bad[x][w];
        });
        ws.all = meet(ws.all, good);
        ws.variants.push_back(good);
      }
      byBundle.push_back(move(ws));
    }
  }
};
bool partition(const array<bool, 65536> &bad, unsigned rest,
               array<unsigned, 6> &b, int done) {
  if (!rest)
    return true;
  unsigned a = rest & -rest;
  for (unsigned x = rest ^ a; x; x &= x - 1)
    for (unsigned y = x & (x - 1); y; y &= y - 1) {
      unsigned triple = a | (x & -x) | (y & -y);
      bool ok = true;
      for (int i = 0; i < done; ++i)
        if (bad[b[i] | triple]) {
          ok = false;
          break;
        }
      if (ok) {
        b.at(done) = triple;
        if (partition(bad, rest ^ triple, b, done + 1))
          return true;
      }
    }
  return false;
}
struct Node {
  vector<pair<int, int>> edges;
  Scores universal;
  Count covers, models;
};
struct Search {
  const Catalogue &c;
  int root;
  const Layouts &w;
  vector<vector<int>> at;
  // Node zero denotes a dead end and one denotes the empty remaining set.
  vector<Node> nodes{{{}, ones(), 0, 0}, {{}, ones(), 1, 1}};
  unordered_map<Mask, int> memo;
  vector<int> selected;
  vector<pair<int, int>> actual;
  uint64_t splits = 0, direct = 0, subtrees = 0;
  Search(const Catalogue &cat, int v, const Layouts &ws)
      : c(cat), root(v), w(ws), at(cat.m.orbits) {
    for (int i = 0; i < int(c.bundles.size()); ++i)
      for (Mask x = c.bundles[i].occupied; x; x &= x - 1)
        at[lowest(x)].push_back(i);
  }
  int pivot(Mask free) const {
    int p = lowest(free);
    for (Mask x = free; x; x &= x - 1) {
      int q = lowest(x);
      if (at[q].size() < at[p].size())
        p = q;
    }
    return p;
  }
  int build(Mask free) {
    if (!free)
      return 1;
    auto it = memo.find(free);
    if (it != memo.end())
      return it->second;
    Node n{{}, ones(), 0, 0};
    for (int i : at[pivot(free)]) {
      auto &b = c.bundles[i];
      if ((b.occupied & free) != b.occupied)
        continue;
      int j = build(free ^ b.occupied);
      if (j == 0)
        continue;
      auto &a = nodes[j];
      n.edges.emplace_back(i, j);
      n.universal = meet(n.universal, meet(w.byBundle[i].all, a.universal));
      n.covers += a.covers;
      n.models += b.variants.size() * a.models;
    }
    int id = 0;
    if (!n.edges.empty()) {
      id = nodes.size();
      nodes.push_back(move(n));
    }
    memo.emplace(free, id);
    return id;
  }
  bool fullPalette() {
    ++direct;
    array<bool, 65536> bad{}, used{};
    int colors = 0;
    for (auto [id, var] : actual) {
      auto &b = c.bundles[id];
      auto base = b.variants[var];
      vector<Row> checked;
      for (auto &image : c.m.images) {
        Row row;
        for (int i = 0; i < 8; ++i)
          row[i] = image[base[i]];
        sort(row.begin(), row.end());
        if (find(checked.begin(), checked.end(), row) != checked.end())
          continue;
        checked.push_back(row);
        ++colors;
        unsigned vertices = 0;
        for (unsigned e : row) {
          assert(!used[e] && !(vertices & e));
          used[e] = true;
          vertices |= e;
        }
        assert(vertices == 65535);
        closed(row, [&](unsigned u) { bad[u] = true; });
      }
      assert(int(checked.size()) == b.length);
    }
    assert(colors == 15);
    array<unsigned, 6> blocks{1u << root};
    return partition(bad, 65535 ^ (1u << root), blocks, 1);
  }
  bool variants(size_t k, Scores pass, const vector<Scores> &suffix) {
    if (common(meet(pass, suffix[k])))
      return true;
    if (k == selected.size())
      return fullPalette();
    int id = selected[k];
    auto &vals = w.byBundle[id].variants;
    for (int j = 0; j < int(vals.size()); ++j) {
      actual.emplace_back(id, j);
      if (!variants(k + 1, meet(pass, vals[j]), suffix))
        return false;
      actual.pop_back();
    }
    return true;
  }
  bool walk(int id, Scores pass) {
    if (id == 0)
      return true;
    const Node &n = nodes[id];
    if (common(meet(pass, n.universal))) {
      ++subtrees;
      return true;
    }
    if (id == 1) {
      ++splits;
      vector<Scores> suffix(selected.size() + 1, ones());
      for (int i = int(selected.size()) - 1; i >= 0; --i)
        suffix[i] = meet(suffix[i + 1], w.byBundle[selected[i]].all);
      return variants(0, ones(), suffix);
    }
    for (auto [i, j] : n.edges) {
      selected.push_back(i);
      if (!walk(j, meet(pass, w.byBundle[i].all)))
        return false;
      selected.pop_back();
    }
    return true;
  }
};
bool number(const char *s, int &out) {
  char *e = nullptr;
  long n = strtol(s, &e, 10);
  if (s == e || *e || n < 0 || n > 2000000)
    return false;
  out = n;
  return true;
}
int main(int argc, char **argv) {
  if (argc < 3 || argc > 5)
    return 2;
  Motion g(argv[1]);
  if (argc == 3 && string(argv[2]) == "count") {
    Catalogue cat(g);
    assert(cat.matchings == 2027025);
    CoverCount count(cat);
    auto [covers, models] = count.count((Mask(1) << g.orbits) - 1);
    cout << "independent type " << argv[1] << ", weighted covers "
         << decimal(covers) << ", weighted palettes " << decimal(models)
         << endl;
    return 0;
  }
  int root, shard = 0, stride = 1;
  if (!number(argv[2], root) ||
      find(g.roots.begin(), g.roots.end(), root) == g.roots.end() ||
      (argc >= 4 && !number(argv[3], shard)) ||
      (argc >= 5 && !number(argv[4], stride)) || shard >= stride)
    return 2;
  Catalogue c(g);
  assert(c.matchings == 2027025);
  Layouts w(c, root);
  Search s(c, root, w);
  Mask all = (Mask(1) << g.orbits) - 1;
  int anchor = s.pivot(all);
  Centralizer group(g, root, anchor);
  auto reps = group.heads(c, s.at[anchor]);
  cout << "type " << argv[1] << ", root " << root << ", edge orbits "
       << g.orbits << ", anchor " << anchor << ", heads " << s.at[anchor].size()
       << ", symmetries " << group.maps.size() << ", representatives "
       << reps.size() << endl;
  Count covers = 0, models = 0;
  int done = 0;
  for (int k = shard; k < int(reps.size()); k += stride) {
    auto [i, weight] = reps[k];
    auto &b = c.bundles[i];
    int j = s.build(all ^ b.occupied);
    s.selected = {i};
    if (!s.walk(j, w.byBundle[i].all)) {
      cerr << "Unresolved palette at representative " << k << endl;
      return 1;
    }
    covers += weight * s.nodes[j].covers;
    models += weight * b.variants.size() * s.nodes[j].models;
    ++done;
  }
  cout << "checked type " << argv[1] << ", root " << root << ", shard " << shard
       << "/" << stride << ", representatives " << done << ", weighted covers "
       << decimal(covers) << ", weighted palettes " << decimal(models)
       << ", covers split " << s.splits << ", direct searches " << s.direct
       << endl;
}
