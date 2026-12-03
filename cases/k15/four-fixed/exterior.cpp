#include "layout.hpp"
#include <unordered_map>
#include <unordered_set>

struct OrbitEdge {
  unsigned x, y, phase;
};
struct Option {
  Word spokes;
  vector<pair<Row, Scores>> actual;
  Scores common;
};
struct Outside {
  Word mask;
  int kind;
  vector<Option> options;
  Scores common;
};
Scores intersect(Scores x, const Scores &y) {
  for (int w = 0; w < windows; ++w)
    x[w] &= y[w];
  return x;
}
bool winsAny(const Scores &x) {
  for (auto v : x)
    if (v)
      return true;
  return false;
}

struct Library {
  vector<OrbitEdge> edges;
  vector<Outside> rows;
  array<vector<int>, 24> regularAt, irregularAt;
  vector<int> regular;
  unordered_map<Word, int> index;
  Library(const Fixed &f, const Layouts &layouts) {
    unsigned occupied[6][6] = {};
    for (auto &row : f)
      for (auto e : row) {
        int u = bit(e) - 4, v = bit(e & (e - 1)) - 4;
        if (u < 0 || v < 0 || u / 2 == v / 2)
          continue;
        unsigned mask = 1u << ((u ^ v) & 1);
        occupied[u / 2][v / 2] |= mask;
        occupied[v / 2][u / 2] |= mask;
      }
    for (unsigned a = 0; a < 6; ++a)
      for (unsigned b = a + 1; b < 6; ++b)
        for (unsigned p = 0; p < 2; ++p)
          if (!(occupied[a][b] & (1u << p)))
            edges.push_back({a, b, p});
    assert(edges.size() == 24);
    for (int d = 3; d < 24; ++d)
      for (int c = 2; c < d; ++c)
        for (int b = 1; b < c; ++b)
          for (int a = 0; a < b; ++a)
            build({a, b, c, d}, layouts);
  }
  void build(const array<int, 4> &ix, const Layouts &layouts) {
    Word mask = 0;
    array<int, 6> degree{};
    array<unsigned, 4> seen{};
    int filled = 0;
    for (int k : ix) {
      auto e = edges[k];
      auto ringPair = (1u << e.x) | (1u << e.y);
      if (find(seen.begin(), seen.begin() + filled, ringPair) !=
          seen.begin() + filled)
        return;
      seen[filled++] = ringPair;
      if (++degree[e.x] > 2 || ++degree[e.y] > 2)
        return;
      mask |= 1u << k;
    }
    map<Word, Option> options;
    for (int signs = 0; signs < 16; ++signs) {
      unsigned used = 0;
      Row row{};
      for (int j = 0; j < 4; ++j) {
        auto e = edges[ix[j]];
        auto phase = (signs >> j) & 1;
        row[4 + j] = edge(vertex(e.x, phase), vertex(e.y, phase ^ e.phase));
        used |= row[4 + j];
      }
      if (__builtin_popcount(used) != 8)
        continue;
      array<int, 4> ends{};
      int n = 0;
      for (int v = 4; v < 16; ++v)
        if (!(used & (1u << v)))
          ends[n++] = v;
      assert(n == 4);
      do {
        // Choose one representative of each pair of reflected colors.
        if (ends[3] % 2)
          continue;
        Word spokes = 0;
        for (int v = 0; v < 4; ++v) {
          row[v] = edge(v, ends[v]);
          spokes |= 1u << (6 * v + (ends[v] - 4) / 2);
        }
        auto [it, first] = options.try_emplace(spokes);
        auto &opt = it->second;
        if (first) {
          opt.spokes = spokes;
          opt.common.fill(full);
        }
        assert(validRow(row));
        auto win = layouts.wins(row);
        opt.common = intersect(opt.common, win);
        opt.actual.emplace_back(row, win);
      } while (next_permutation(ends.begin(), ends.end()));
    }
    if (options.empty())
      return;
    Outside out;
    out.mask = mask;
    out.kind = count(degree.begin(), degree.end(), 1) / 2;
    out.common.fill(full);
    for (auto &kv : options) {
      out.common = intersect(out.common, kv.second.common);
      out.options.push_back(move(kv.second));
    }
    index.emplace(mask, rows.size());
    if (out.kind == 0) {
      regular.push_back(rows.size());
      for (int j : ix)
        regularAt[j].push_back(rows.size());
    } else {
      for (int j : ix)
        irregularAt[j].push_back(rows.size());
    }
    rows.push_back(move(out));
  }
};

struct Metrics {
  uint64_t exterior = 0, solvedCommon = 0, visits = 0, leaves = 0, direct = 0;
};
using Deck = array<const Outside *, 6>;
using Choices = array<const Option *, 6>;
using Palette = array<const Row *, 6>;

bool findTriple(const array<bool, 65536> &bad, unsigned left,
                array<unsigned, 6> &groups, int g) {
  if (!left)
    return true;
  unsigned first = left & -left;
  for (unsigned b = left ^ first; b; b &= b - 1)
    for (unsigned c = b & (b - 1); c; c &= c - 1) {
      unsigned t = first | (b & -b) | (c & -c);
      bool ok = true;
      for (int i = 0; i < g; ++i)
        if (bad[t | groups[i]]) {
          ok = false;
          break;
        }
      if (ok) {
        groups.at(g) = t;
        if (findTriple(bad, left ^ t, groups, g + 1))
          return true;
      }
    }
  return false;
}
bool direct(const Fixed &fixed, const Palette &pal, int root) {
  array<bool, 65536> bad{};
  array<bool, 65536> taken{};
  auto mark = [&](const Row &row) {
    assert(validRow(row));
    for (unsigned e : row) {
      assert(!taken[e]);
      taken[e] = true;
    }
    closedCuts(row, [&](unsigned s) { bad[s] = true; });
  };
  for (auto &row : fixed)
    mark(row);
  for (auto r : pal) {
    mark(*r);
    Row reflected;
    transform(r->begin(), r->end(), reflected.begin(), reflectSet);
    mark(reflected);
  }
  array<unsigned, 6> groups{1u << root};
  return findTriple(bad, 65535 ^ (1u << root), groups, 1);
}
struct Verify {
  const Fixed &fixed;
  int root;
  Metrics stats{};
  bool actual(int i, Scores pass, const Choices &chosen,
              const array<Scores, 7> &suffix, Palette &pal) {
    if (winsAny(intersect(pass, suffix[i])))
      return true;
    if (i == 6) {
      ++stats.direct;
      return direct(fixed, pal, root);
    }
    for (auto &variant : chosen[i]->actual) {
      pal[i] = &variant.first;
      if (!actual(i + 1, intersect(pass, variant.second), chosen, suffix, pal))
        return false;
    }
    return true;
  }
  bool assign(int i, Word used, Scores common, const Deck &deck,
              Choices &chosen, const array<Scores, 7> &remainder) {
    if (winsAny(intersect(common, remainder[i])))
      return true;
    if (i == 6) {
      assert(used == 0xffffffu);
      ++stats.leaves;
      array<Scores, 7> suffix;
      suffix[6].fill(full);
      for (int j = 5; j >= 0; --j)
        suffix[j] = intersect(suffix[j + 1], chosen[j]->common);
      Palette pal{};
      Scores pass;
      pass.fill(full);
      return actual(0, pass, chosen, suffix, pal);
    }
    for (auto &opt : deck[i]->options) {
      if (used & opt.spokes)
        continue;
      chosen[i] = &opt;
      ++stats.visits;
      if (!assign(i + 1, used | opt.spokes, intersect(common, opt.common), deck,
                  chosen, remainder))
        return false;
    }
    return true;
  }
  bool check(Deck deck) {
    ++stats.exterior;
    array<Scores, 7> remainder;
    remainder[6].fill(full);
    for (int i = 5; i >= 0; --i)
      remainder[i] = intersect(remainder[i + 1], deck[i]->common);
    if (winsAny(remainder[0])) {
      ++stats.solvedCommon;
      return true;
    }
    Scores start;
    start.fill(full);
    Choices opts{};
    return assign(0, 0, start, deck, opts, remainder);
  }
};

// Order regular rows by their catalog indices, and order exceptional rows by
// their least uncovered orbit. Each exterior partition then occurs once.
struct Search {
  const Library &lib;
  Verify &v;
  Deck deck{};
  int exceptions;
  bool run(int n, Word free, int begin) {
    if (exceptions == 0) {
      if (!free)
        return v.check(deck);
      for (int j : lib.regularAt[__builtin_ctz(free)]) {
        auto &b = lib.rows[j];
        if ((b.mask & free) != b.mask)
          continue;
        deck.at(n) = &b;
        if (!run(n + 1, free ^ b.mask, 0))
          return false;
      }
      return true;
    }
    if (n < 6 - exceptions) {
      for (int k = begin; k < int(lib.regular.size()); ++k) {
        auto &b = lib.rows[lib.regular[k]];
        if ((b.mask & free) != b.mask)
          continue;
        deck.at(n) = &b;
        if (!run(n + 1, free ^ b.mask, k + 1))
          return false;
      }
      return true;
    }
    if (n < 4) {
      for (int j : lib.irregularAt[__builtin_ctz(free)]) {
        const auto &b = lib.rows[j];
        if ((b.mask & free) != b.mask)
          continue;
        deck.at(n) = &b;
        if (!run(n + 1, free ^ b.mask, 0))
          return false;
      }
      return true;
    }
    unsigned first = free & -free;
    // Each unordered split is named by the side containing the least orbit.
    for (Word b = free ^ first; b; b &= b - 1)
      for (Word c = b & (b - 1); c; c &= c - 1)
        for (Word d = c & (c - 1); d; d &= d - 1) {
          Word take = first | (b & -b) | (c & -c) | (d & -d);
          auto p = lib.index.find(take), q = lib.index.find(free ^ take);
          if (p == lib.index.end() || q == lib.index.end())
            continue;
          deck[4] = &lib.rows[p->second];
          deck[5] = &lib.rows[q->second];
          if (deck[4]->kind == 0 || deck[5]->kind == 0)
            continue;
          if (!v.check(deck))
            return false;
        }
    return true;
  }
};
// Relabel only by symmetries of this fixed palette and the prescribed point.
// The induced permutation of the three colors is realized on the fixed K4
// by the corresponding permutation of the three neighbors of vertex 3.
vector<array<Word, 24>> frameActions(const Fixed &fixed, const Library &lib,
                                     int root) {
  vector<array<Word, 24>> acts;
  array<vector<unsigned>, 3> base;
  for (int c = 0; c < 3; ++c) {
    for (auto e : fixed[c])
      if ((e & 15) == 0)
        base[c].push_back(e);
    sort(base[c].begin(), base[c].end());
  }
  array<int, 6> perm{0, 1, 2, 3, 4, 5};
  do {
    if (root == 4 && perm[0] != 0)
      continue;
    for (int flips = 0; flips < 64; flips += 2) {
      auto rename = [&](int v) {
        int r = (v - 4) / 2;
        return vertex(perm[r], (v & 1) ^ ((flips >> r) & 1));
      };
      bool ok = true;
      for (auto &row : base) {
        vector<unsigned> img;
        for (auto e : row)
          img.push_back(edge(rename(bit(e)), rename(bit(e & (e - 1)))));
        sort(img.begin(), img.end());
        if (find(base.begin(), base.end(), img) == base.end()) {
          ok = false;
          break;
        }
      }
      if (!ok)
        continue;
      array<Word, 24> act{};
      for (int i = 0; i < 24; ++i) {
        auto e = lib.edges[i];
        unsigned a = perm[e.x], b = perm[e.y];
        if (a > b)
          swap(a, b);
        unsigned p = e.phase ^ ((flips >> e.x) & 1) ^ ((flips >> e.y) & 1);
        for (int j = 0; j < 24; ++j) {
          auto f = lib.edges[j];
          if (f.x == a && f.y == b && f.phase == p) {
            act[i] = 1u << j;
            break;
          }
        }
        assert(act[i]);
      }
      if (find(acts.begin(), acts.end(), act) == acts.end())
        acts.push_back(act);
    }
  } while (next_permutation(perm.begin(), perm.end()));
  assert(!acts.empty());
  return acts;
}

// Four or five exceptional rows leave two or one regular rows. Take the
// unordered regular prefix up to exactly the above marked-frame relabelings.
bool normalizedPrefixes(Search &s, const Fixed &fixed, int root, int shard,
                        int shards, ostream *masks, bool planOnly) {
  const auto &lib = s.lib;
  auto acts = frameActions(fixed, lib, root);
  vector<vector<int>> images;
  for (auto &act : acts) {
    vector<int> dest(lib.rows.size(), -1);
    for (int i : lib.regular) {
      Word m = 0;
      for (Word v = lib.rows[i].mask; v; v &= v - 1)
        m |= act[__builtin_ctz(v)];
      int j = lib.index.at(m);
      assert(!lib.rows[j].kind);
      dest[i] = j;
    }
    images.push_back(move(dest));
  }
  unordered_set<uint64_t> seen;
  size_t total = 0;
  int orbit = 0;
  auto key = [](int a, int b) {
    return (uint64_t(min(a, b)) << 32) | unsigned(max(a, b));
  };
  auto verify = [&](int i, int j) {
    ++total;
    auto k = key(i, j);
    if (seen.count(k))
      return true;
    auto n = seen.size();
    const bool selected = orbit++ % shards == shard;
    for (auto &img : images) {
      bool inserted = seen.insert(key(img[i], img[j])).second;
      if (selected && masks && inserted)
        *masks << lib.rows[img[i]].mask << '\n';
    }
    if (!selected || planOnly) return true;
    uint64_t extra = seen.size() - n - 1;
    auto before = s.v.stats;
    s.deck[0] = &lib.rows[i];
    Word free = 0xffffffu ^ lib.rows[i].mask;
    int len = 1;
    if (i != j) {
      s.deck[1] = &lib.rows[j];
      free ^= lib.rows[j].mask;
      ++len;
    }
    if (!s.run(len, free, 0))
      return false;
    s.v.stats.exterior += extra * (s.v.stats.exterior - before.exterior);
    s.v.stats.solvedCommon +=
        extra * (s.v.stats.solvedCommon - before.solvedCommon);
    return true;
  };
  for (unsigned a = 0; a < lib.regular.size(); ++a) {
    int i = lib.regular[a];
    if (s.exceptions == 5) {
      if (!verify(i, i))
        return false;
      continue;
    }
    for (unsigned b = 0; b < a; ++b) {
      int j = lib.regular[b];
      if (!(lib.rows[i].mask & lib.rows[j].mask) && !verify(i, j))
        return false;
    }
  }
  assert(seen.size() == total);
  return true;
}

int main(int argc, char **argv) {
  if (argc != 5 && argc != 9)
    return 2;
  int frame = stoi(argv[2]), root = stoi(argv[3]), exceptions = stoi(argv[4]);
  if (frame < 0 || (root != 3 && root != 4) ||
      (exceptions != 0 && (exceptions < 2 || exceptions > 6)))
    return 2;
  int shard = 0, shards = 1;
  bool planOnly = false;
  ofstream masks;
  if (argc == 9) {
    string mode = argv[5];
    if (exceptions != 5 || (mode != "--shard" && mode != "--plan")) return 2;
    planOnly = mode == "--plan";
    shard = stoi(argv[6]); shards = stoi(argv[7]);
    if (shard < 0 || shard >= shards) return 2;
    masks.exceptions(ios::badbit | ios::failbit);
    masks.open(argv[8]);
  }
  ifstream file(argv[1]);
  Fixed fixed{};
  for (int i = 0; i <= frame; ++i)
    for (int c = 0; c < 3; ++c) {
      fixed[c][0] = edge(3, c);
      fixed[c][1] = edge((c + 1) % 3, (c + 2) % 3);
      for (int j = 2; j < 8; ++j)
        if (!(file >> fixed[c][j]))
          return 2;
      if (!validRow(fixed[c]))
        return 2;
    }
  Layouts layouts(fixed, root);
  Library lib(fixed, layouts);
  Verify v{fixed, root};
  Search s{lib, v, {}, exceptions};
  bool success = (exceptions == 4 || exceptions == 5)
                     ? normalizedPrefixes(s, fixed, root, shard, shards,
                                          argc == 9 ? &masks : nullptr, planOnly)
                     : s.run(0, 0xffffffu, 0);
  if (!success) {
    cerr << "Unresolved palette in frame " << frame << endl;
    return 1;
  }
  if (planOnly) return 0;
  auto &m = v.stats;
  cout << "frame " << frame << ", singleton " << root << ", exceptions "
       << exceptions << ", exterior covers " << m.exterior
       << ", universally covered " << m.solvedCommon << ", compatible prefixes "
       << m.visits << ", variant-level assignments " << m.leaves
       << ", direct searches " << m.direct << endl;
}
