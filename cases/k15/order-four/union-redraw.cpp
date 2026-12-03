#include "matching-orbits.hpp"

#include <memory>
using Subset = unsigned;
using ColorRow = array<Subset, 256>;
using Pairing = array<unsigned char, 3>;
using Samples = array<array<unsigned, 15>, windows * 128>;

unsigned edgeIndex(unsigned edgeMask) {
  int a = first(edgeMask);
  int b = first(edgeMask & (edgeMask - 1));
  return 16 * a + b;
}
struct Cuts {
  array<vector<Pairing>, 65536> pairs;
  Samples samples;
  vector<Scores> losses;
  explicit Cuts(int root) : losses(65536) {
    size_t layout = 0;
    array<int, 15> vertices{};
    int n = 0;
    for (int x = 0; x < 16; ++x)
      if (x != root)
        vertices[n++] = x;
    mt19937 rng(440981);
    for (auto &sample : samples) {
      shuffle(vertices.begin(), vertices.end(), rng);
      array<unsigned, 6> blocks{1u << root};
      for (int i = 0; i < 15; ++i)
        blocks[1 + i / 3] |= 1u << vertices[i];
      int k = 0;
      for (int i = 1; i < 6; ++i)
        for (int j = 0; j < i; ++j) {
          auto u = blocks[i] | blocks[j];
          sample[k++] = u;
          losses[u][layout / 128] |= Bits(1) << (layout % 128);
          if (pairs[u].empty()) {
            Pairing p{};
            generate(u, u, 0, p);
          }
        }
      ++layout;
    }
  }
  void generate(unsigned cut, unsigned free, int i, Pairing &p) {
    if (!free) {
      pairs[cut].push_back(p);
      return;
    }
    unsigned a = free & -free;
    unsigned rest = free ^ a;
    for (unsigned b = rest; b; b &= b - 1) {
      unsigned e = a | (b & -b);
      p.at(i) = edgeIndex(e);
      generate(cut, free ^ e, i + 1, p);
    }
  }
};
// A perfect matching closes a cut precisely when both sides can be matched
// internally. This permits every matching on the selected edges, including
// matchings that never occur in any proper recoloring of their union.
struct PossibleMatching {
  array<unsigned, 16> adj{};
  array<signed char, 65536> memo;
  PossibleMatching(const ColorRow &colors, Subset moving) {
    memo.fill(-1);
    memo[0] = 1;
    for (int x = 0; x < 16; ++x)
      for (int y = x + 1; y < 16; ++y)
        if (colors[16 * x + y] & moving) {
          adj[x] |= 1u << y;
          adj[y] |= 1u << x;
        }
  }
  bool perfect(unsigned free) {
    auto &val = memo[free];
    if (val >= 0)
      return val;
    int x = first(free);
    auto rest = free ^ (1u << x);
    for (unsigned y = rest & adj[x]; y; y &= y - 1)
      if (perfect(rest ^ (y & -y))) {
        val = 1;
        return true;
      }
    val = 0;
    return false;
  }
  bool closes(unsigned cut) { return perfect(cut) && perfect(65535 ^ cut); }
};
struct Robust {
  const Catalogue &cat;
  const Search &search;
  const Layouts &layouts;
  int root;
  Cuts cuts;
  vector<unsigned> options;
  vector<uint64_t> containing;
  size_t words;
  vector<const Row *> palette;
  uint64_t bases = 0, fallbacks = 0, directTests = 0;
  Robust(const Catalogue &c, const Search &s, const Layouts &w, int v, int k)
      : cat(c), search(s), layouts(w), root(v), cuts(v) {
    for (unsigned t = 0; t < (1u << 15); ++t)
      if (__builtin_popcount(t) == k)
        options.push_back(t);
    words = (options.size() + 63) / 64;
    containing.resize(32768 * words);
    for (size_t i = 0; i < options.size(); ++i) {
      auto m = options[i];
      for (auto sub = m; sub; sub = (sub - 1) & m)
        if (__builtin_popcount(sub) <= 3)
          containing[words * sub + i / 64] |= uint64_t(1) << (i % 64);
    }
  }
  uint64_t splitSelections = 0, recolorings = 0, coveredBranches = 0;
  vector<Scores> rowScores;
  vector<bool> scored;
  Scores wins(const Row &r) {
    if (scored.empty()) {
      scored.resize(2027025);
      rowScores.resize(2027025);
    }
    array<unsigned, 16> mate{};
    for (unsigned e : r) {
      int a = first(e), b = first(e & (e - 1));
      mate[a] = b;
      mate[b] = a;
    }
    unsigned unused = 65535, id = 0;
    while (unused) {
      int a = first(unused), b = mate[a];
      unused ^= 1u << a;
      assert(unused & (1u << b));
      id = id * __builtin_popcount(unused) +
           __builtin_popcount(unused & ((1u << b) - 1));
      unused ^= 1u << b;
    }
    if (!scored.at(id)) {
      auto good = ones();
      closed(r, [&](unsigned cut) {
        for (int i = 0; i < windows; ++i)
          good[i] &= ~cuts.losses[cut][i];
      });
      rowScores[id] = good;
      scored[id] = true;
    }
    return rowScores[id];
  }
  bool shared(PossibleMatching &graph, Scores base) const {
    for (int w = 0; w < windows; ++w) {
      Bits flags = base[w];
      for (int half = 0; half < 2; ++half) {
        uint64_t slice = uint64_t(flags >> (64 * half));
        for (; slice; slice &= slice - 1) {
          int idx = 128 * w + 64 * half + lowest(slice);
          bool works = true;
          for (unsigned cut : cuts.samples[idx])
            if (graph.closes(cut)) {
              works = false;
              break;
            }
          if (works)
            return true;
        }
      }
    }
    return false;
  }
  struct Candidate {
    Bits edges;
    Row row;
    Scores good;
  };
  void collect(const array<unsigned, 16> &adj, unsigned free, Row &row,
               int used, Bits edges, vector<Candidate> &out) {
    if (!free) {
      assert(used == 8);
      out.push_back({edges, row, wins(row)});
      return;
    }
    int a = first(free);
    for (unsigned partners = adj[a] & free; partners;
         partners &= partners - 1) {
      int b = first(partners);
      unsigned e = edge(a, b);
      row.at(used) = e;
      // The upper-triangular index b*(b-1)/2+a is in [0,119].
      collect(adj, free ^ e, row, used + 1,
              edges | (Bits(1) << (b * (b - 1) / 2 + a)), out);
    }
  }
  // At each branch prescribe the least remaining edge at zero. Distinct
  // colors in a proper redraw correspond to disjoint candidate matchings.
  bool covers(const vector<const Candidate *> &available, unsigned neighbors,
              Scores fixedWins, vector<Row> &fixed) {
    if (!neighbors) {
      assert(fixed.size() == 15);
      ++recolorings;
      if (common(fixedWins))
        return true;
      ++directTests;
      array<bool, 65536> bad{};
      for (const Row &r : fixed)
        closed(r, [&](unsigned x) { bad[x] = true; });
      array<unsigned, 6> blocks{1u << root};
      return partition(bad, 65535 ^ (1u << root), blocks, 1);
    }
    Scores shared = fixedWins;
    for (auto r : available)
      shared = meet(shared, r->good);
    if (common(shared)) {
      ++coveredBranches;
      return true;
    }
    unsigned e = neighbors & -neighbors;
    for (auto r : available) {
      if (!(r->row[0] & e))
        continue;
      vector<const Candidate *> next;
      for (auto t : available)
        if (!(t->edges & r->edges))
          next.push_back(t);
      fixed.push_back(r->row);
      bool ok = covers(next, neighbors ^ e, meet(fixedWins, r->good), fixed);
      fixed.pop_back();
      if (!ok)
        return false;
    }
    return true;
  }
  bool fallback(const ColorRow &colors, Subset selected, Scores base) {
    ++fallbacks;
    PossibleMatching graph(colors, selected);
    if (shared(graph, base))
      return true;
    ++splitSelections;
    vector<Row> fixed;
    auto good = ones();
    for (int i = 0; i < 15; ++i)
      if (!(selected & (1u << i))) {
        fixed.push_back(*palette[i]);
        good = meet(good, wins(*palette[i]));
      }
    auto before = recolorings + coveredBranches;
    vector<Candidate> candidates;
    Row row{};
    collect(graph.adj, 65535, row, 0, 0, candidates);
    vector<const Candidate *> available;
    for (const auto &r : candidates)
      available.push_back(&r);
    bool ok = covers(available, graph.adj[0], good, fixed);
    assert(recolorings + coveredBranches > before);
    return ok;
  }
  bool check(Scores base) {
    assert(palette.size() == 15);
    ++bases;
    ColorRow colors{};
    for (int i = 0; i < 15; ++i)
      for (unsigned e : *palette[i]) {
        unsigned pair = edgeIndex(e);
        assert(!colors[pair]);
        colors[pair] = 1u << i;
      }
    vector<uint64_t> left(words, ~uint64_t(0)), bad(words);
    if (options.size() % 64)
      left.back() = (uint64_t(1) << (options.size() % 64)) - 1;
    unsigned tried = 0;
    for (int w = 0; w < windows && tried < 40; ++w)
      for (int half = 0; half < 2; ++half) {
        auto flags = uint64_t(base[w] >> (64 * half));
        for (; flags && tried < 40; flags &= flags - 1, ++tried) {
          int idx = 128 * w + 64 * half + lowest(flags);
          fill(bad.begin(), bad.end(), 0);
          for (unsigned cut : cuts.samples[idx]) {
            for (auto &p : cuts.pairs[cut]) {
              unsigned sig = colors[p[0]] | colors[p[1]] | colors[p[2]];
              assert(__builtin_popcount(sig) >= 2);
              const auto *lose = &containing[words * sig];
              for (size_t j = 0; j < words; ++j)
                bad[j] |= lose[j];
            }
          }
          bool any = false;
          for (size_t j = 0; j < words; ++j) {
            left[j] &= bad[j];
            any |= left[j] != 0;
          }
          if (!any)
            return true;
        }
      }
    for (size_t j = 0; j < words; ++j)
      for (auto b = left[j]; b; b &= b - 1)
        if (!fallback(colors, options.at(64 * j + lowest(b)), base)) {
          return false;
        }
    return true;
  }
  bool withBundle(int id, int next, Scores good) {
    const auto &b = cat.bundles[id];
    for (size_t v = 0; v < b.variants.size(); ++v) {
      const auto &r = b.variants[v];
      vector<Row> rows;
      rows.reserve(b.length);
      for (auto &image : cat.m.images) {
        Row row;
        for (int i = 0; i < 8; ++i)
          row[i] = image[r[i]];
        sort(row.begin(), row.end());
        if (find(rows.begin(), rows.end(), row) == rows.end())
          rows.push_back(row);
      }
      assert(int(rows.size()) == b.length);
      for (const auto &row : rows)
        palette.push_back(&row);
      bool ok = walk(next, meet(good, layouts.byBundle[id].variants[v]));
      palette.resize(palette.size() - rows.size());
      if (!ok)
        return false;
    }
    return true;
  }
  bool walk(int node, Scores good) {
    if (node == 0)
      return true;
    if (node == 1)
      return check(good);
    for (auto [id, child] : search.nodes[node].edges)
      if (!withBundle(id, child, good))
        return false;
    return true;
  }
};
int main(int argc, char **argv) {
  int k, shard, stride;
  if (argc != 4 || !number(argv[1], k) || k < 3 || k > 6 ||
      !number(argv[2], shard) || !number(argv[3], stride) || shard >= stride)
    return 2;
  Motion g("88");
  Catalogue cat(g);
  Layouts layouts(cat, 0);
  Search s(cat, 0, layouts);
  Mask all = (Mask(1) << g.orbits) - 1;
  int anchor = s.pivot(all);
  Centralizer group(g, 0, anchor);
  auto heads = group.heads(cat, s.at[anchor]);
  assert(heads.size() == 18);
  auto proof = make_unique<Robust>(cat, s, layouts, 0, k);
  Count weighted = 0;
  int n = 0;
  for (int i = shard; i < int(heads.size()); i += stride) {
    auto [id, weight] = heads[i];
    auto &b = cat.bundles[id];
    int next = s.build(all ^ b.occupied);
    auto before = proof->bases;
    if (!proof->withBundle(id, next, ones())) {
      cerr << "Unresolved selection in class " << i << endl;
      return 1;
    }
    assert(proof->bases - before == b.variants.size() * s.nodes[next].models);
    weighted += weight * (proof->bases - before);
    ++n;
  }
  if (stride == 1) {
    assert(proof->bases == 438528 && weighted == 1709056);
  }
  cout << "colors " << k << ", shard " << shard << "/" << stride << ", classes "
       << n << ", weighted palettes " << decimal(weighted)
       << ", actual palettes " << proof->bases << ", selections "
       << proof->bases * proof->options.size() << ", complement checks "
       << proof->fallbacks << ", selections split " << proof->splitSelections
       << ", factorizations checked individually " << proof->recolorings
       << ", branches covered " << proof->coveredBranches
       << ", direct searches " << proof->directTests << endl;
}
