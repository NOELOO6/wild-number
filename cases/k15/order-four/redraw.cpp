#include "matching-orbits.hpp"

struct Matching {
  array<int, 16> mate;
  int id;
  explicit Matching(const Row &row) {
    unsigned used = 0;
    for (auto e : row) {
      assert(__builtin_popcount(e) == 2 && !(used & e));
      used |= e;
      int a = first(e), b = first(e & (e - 1));
      mate[a] = b;
      mate[b] = a;
    }
    assert(used == 65535);
    id = rank(mate);
  }
  explicit Matching(const array<int, 16> &m) : mate(m), id(rank(m)) {}
  static int rank(const array<int, 16> &m) {
    // Mixed radix ordinal for the least-free-point matching recursion.
    unsigned unused = 65535;
    int index = 0;
    while (unused) {
      int a = first(unused), b = m[a];
      unused ^= 1u << a;
      assert(unused & (1u << b));
      index = index * __builtin_popcount(unused) +
              __builtin_popcount(unused & ((1u << b) - 1));
      unused ^= 1u << b;
    }
    assert(index < 2027025);
    return index;
  }
  Row edges() const {
    Row r;
    int k = 0;
    for (int i = 0; i < 16; ++i)
      if (i < mate[i])
        r.at(k++) = edge(i, mate[i]);
    assert(k == 8);
    return r;
  }
};
struct PairEntry {
  uint64_t key = ~uint64_t(0);
  Scores universal;
};
struct Redraws {
  const Catalogue &cat;
  const Search &search;
  int root;
  vector<Scores> losses, computed;
  vector<bool> initialized;
  vector<PairEntry> cache;
  vector<Matching> palette;
  uint64_t bases = 0, pairs = 0, split = 0, direct = 0, commonFailure = 0;
  Redraws(const Catalogue &c, const Search &s, int v)
      : cat(c), search(s), root(v), losses(65536), computed(2027025),
        initialized(2027025), cache(1u << 18) {
    mt19937 rng(440981);
    array<int, 15> pts{};
    int n = 0;
    for (int j = 0; j < 16; ++j)
      if (j != root)
        pts[n++] = j;
    for (int i = 0; i < windows * 128; ++i) {
      shuffle(pts.begin(), pts.end(), rng);
      array<unsigned, 6> blocks{1u << root};
      for (int k = 0; k < 15; ++k)
        blocks[1 + k / 3] |= 1u << pts[k];
      for (int k = 1; k < 6; ++k)
        for (int j = 0; j < k; ++j)
          losses[blocks[j] | blocks[k]][i / 128] |= Bits(1) << (i % 128);
    }
  }
  const Scores &wins(const Matching &m) {
    if (!initialized[m.id]) {
      Scores val = ones();
      closed(m.edges(), [&](unsigned cut) {
        for (int k = 0; k < windows; ++k)
          val[k] &= ~losses[cut][k];
      });
      computed[m.id] = val;
      initialized[m.id] = true;
    }
    return computed[m.id];
  }
  template <class F>
  bool switches(const Matching &a, const Matching &b, F apply) {
    unsigned remaining = 65535;
    array<unsigned, 4> loops{};
    int count = 0;
    while (remaining) {
      int start = first(remaining), pos = start;
      unsigned loop = 0;
      do {
        loop |= 1u << pos;
        pos = a.mate[pos];
        loop |= 1u << pos;
        pos = b.mate[pos];
      } while (pos != start);
      assert(!(loop & ~remaining) && __builtin_popcount(loop) >= 4);
      loops.at(count++) = loop;
      remaining ^= loop;
    }
    for (unsigned subset = 0; subset < (1u << (count - 1)); ++subset) {
      // Keep the last component unchanged to remove global color exchange.
      if (subset == 0) {
        if (!apply(a, b))
          return false;
        continue;
      }
      unsigned changed = 0;
      for (int j = 0; j < count - 1; ++j)
        if (subset & (1u << j))
          changed |= loops[j];
      auto x = a.mate, y = b.mate;
      for (unsigned v = changed; v; v &= v - 1) {
        int k = first(v);
        swap(x[k], y[k]);
      }
      if (!apply(Matching(x), Matching(y)))
        return false;
    }
    return true;
  }
  bool checkDirect(int i, int j, const Matching &x, const Matching &y) {
    ++direct;
    array<bool, 65536> bad{}, used{};
    for (int k = 0; k < 15; ++k) {
      auto row = (k == i ? x : k == j ? y : palette[k]).edges();
      for (auto e : row) {
        assert(!used[e]);
        used[e] = true;
      }
      closed(row, [&](unsigned cut) { bad[cut] = true; });
    }
    array<unsigned, 6> b{1u << root};
    return partition(bad, 65535 ^ (1u << root), b, 1);
  }
  bool check() {
    assert(palette.size() == 15);
    ++bases;
    Scores base = ones();
    for (auto &m : palette)
      base = meet(base, wins(m));
    for (int i = 1; i < 15; ++i)
      for (int j = 0; j < i; ++j) {
        ++pairs;
        auto &a = palette[i];
        auto &b = palette[j];
        uint64_t key = (uint64_t(min(a.id, b.id)) << 21) | max(a.id, b.id);
        auto &entry = cache[(key * 11400714819323198485ull) >> (64 - 18)];
        if (entry.key != key) {
          entry.key = key;
          entry.universal = ones();
          switches(a, b, [&](const Matching &x, const Matching &y) {
            entry.universal = meet(entry.universal, meet(wins(x), wins(y)));
            return true;
          });
        }
        if (common(meet(base, entry.universal)))
          continue;
        ++commonFailure;
        Scores others = ones();
        for (int k = 0; k < 15; ++k)
          if (k != i && k != j)
            others = meet(others, wins(palette[k]));
        if (!switches(a, b, [&](const Matching &x, const Matching &y) {
              ++split;
              return common(meet(others, meet(wins(x), wins(y)))) ||
                     checkDirect(i, j, x, y);
            }))
          return false;
      }
    return true;
  }
  bool withBundle(int id, int next) {
    auto &b = cat.bundles[id];
    for (auto &r : b.variants) {
      vector<Row> imgs;
      for (auto &image : cat.m.images) {
        Row row;
        for (int i = 0; i < 8; ++i)
          row[i] = image[r[i]];
        sort(row.begin(), row.end());
        if (find(imgs.begin(), imgs.end(), row) != imgs.end())
          continue;
        imgs.push_back(row);
        palette.emplace_back(row);
      }
      assert(int(imgs.size()) == b.length);
      if (!walk(next))
        return false;
      palette.erase(palette.end() - b.length, palette.end());
    }
    return true;
  }
  bool walk(int node) {
    if (node == 0)
      return true;
    if (node == 1)
      return check();
    for (auto [id, child] : search.nodes[node].edges)
      if (!withBundle(id, child))
        return false;
    return true;
  }
};
int main(int argc, char **argv) {
  int shard, stride;
  if (argc != 3 || !number(argv[1], shard) || !number(argv[2], stride) ||
      shard >= stride)
    return 2;
  Motion g("88");
  Catalogue c(g);
  Layouts w(c, 0);
  Search s(c, 0, w);
  Mask all = (Mask(1) << g.orbits) - 1;
  int anchor = s.pivot(all);
  Centralizer group(g, 0, anchor);
  auto heads = group.heads(c, s.at[anchor]);
  assert(heads.size() == 18);
  Redraws check(c, s, 0);
  Count weighted = 0;
  int n = 0;
  for (int k = shard; k < int(heads.size()); k += stride) {
    auto [id, weight] = heads[k];
    auto &b = c.bundles[id];
    int node = s.build(all ^ b.occupied);
    auto before = check.bases;
    if (!check.withBundle(id, node)) {
      cerr << "Unresolved redraw, initial class " << k << endl;
      return 1;
    }
    assert(check.bases - before == b.variants.size() * s.nodes[node].models);
    weighted += weight * (check.bases - before);
    ++n;
  }
  cout << "redraw shard " << shard << "/" << stride << ", representatives " << n
       << ", weighted bases " << decimal(weighted) << ", checked bases "
       << check.bases << ", checked pairs " << check.pairs
       << ", pairs without a common sampled layout " << check.commonFailure
       << ", individual redraws " << check.split << ", direct searches "
       << check.direct << endl;
}
