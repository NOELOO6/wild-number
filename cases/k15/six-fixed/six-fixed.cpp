#include <algorithm>
#include <array>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Row = array<unsigned, 8>;
struct Starter {
  uint64_t mask;
  Row m;
};
int orbitIndex[16][16], target = 5;
array<Row, 5> fixedColors;
array<vector<Starter>, 5> starters;
int bit(unsigned x) { return __builtin_ctz(x); }
unsigned edge(int i, int j) { return (1u << i) | (1u << j); }
int turn(int v) { return v < 6 ? v : v ^ 1; }
unsigned refl(unsigned e) {
  int a = bit(e);
  return edge(turn(a), turn(bit(e ^ (1 << a))));
}
// Branch on the partner of the least unmatched point. A starter and its
// reflected color must use opposite edges from each occupied orbit.
void enumerateStarters(int r, unsigned free, uint64_t used, Row &m, int k) {
  if (k == 8) {
    assert(!free);
    starters[r].push_back({used, m});
    return;
  }
  assert(free);
  int x = bit(free);
  unsigned rest = free ^ (1u << x);
  for (unsigned b = rest; b; b &= b - 1) {
    int y = bit(b), t = orbitIndex[x][y];
    if (t < 0 || (used >> t & 1))
      continue;
    m.at(k) = edge(x, y);
    enumerateStarters(r, free ^ m[k], used | (uint64_t(1) << t), m, k + 1);
  }
}
void init(array<int, 5> frame) {
  for (auto &deck : starters)
    deck.clear();
  bool used[16][16] = {};
  for (int c = 0; c < 5; ++c) {
    int j = frame[c] / 4, h = (frame[c] / 2) % 2, k = frame[c] % 2;
    vector<int> other;
    for (int i = 0; i < 5; ++i)
      if (i != c)
        other.push_back(i);
    int a = other[0], b = other[j + 1];
    vector<int> rest;
    for (auto v : other)
      if (v != a && v != b)
        rest.push_back(v);
    Row m = {edge(5, c), edge((c + 1) % 5, (c + 4) % 5),
             edge((c + 2) % 5, (c + 3) % 5), edge(6 + 2 * c, 7 + 2 * c)};
    for (int i = 0; i < 2; ++i) {
      m[4 + i] = edge(6 + 2 * a + i, 6 + 2 * b + (i ^ h));
      m[6 + i] = edge(6 + 2 * rest[0] + i, 6 + 2 * rest[1] + (i ^ k));
    }
    fixedColors[c] = m;
    for (auto e : m) {
      int x = bit(e), y = bit(e ^ (1 << x));
      assert(!used[x][y]);
      used[x][y] = used[y][x] = true;
    }
  }
  for (auto &v : orbitIndex)
    fill(begin(v), end(v), -1);
  int n = 0;
  for (int x = 0; x < 16; ++x)
    for (int y = x + 1; y < 16; ++y)
      if (!used[x][y] && orbitIndex[x][y] < 0) {
        int a = turn(x), b = turn(y);
        assert(!used[a][b]);
        orbitIndex[x][y] = orbitIndex[y][x] = orbitIndex[a][b] =
            orbitIndex[b][a] = n++;
      }
  assert(n == 40);
  for (int r = 0; r < 5; ++r) {
    Row m{};
    m[0] = edge(5, 6 + 2 * r);
    enumerateStarters(r, 65535 ^ m[0], uint64_t(1) << orbitIndex[5][6 + 2 * r],
                      m, 1);
  }
}
template <class F> void visitClosed(const Row &m, F f) {
  for (int i = 0; i < 8; ++i)
    for (int j = 0; j < i; ++j) {
      unsigned pair = m[i] | m[j];
      f(pair);
      for (int k = 0; k < j; ++k)
        f(pair | m[k]);
    }
}
void mark(const Row &m, array<bool, 65536> &bad) {
  visitClosed(m, [&](unsigned t) { bad[t] = true; });
}
bool extend(const array<bool, 65536> &blocked, unsigned left,
            vector<unsigned> &groups) {
  if (!left)
    return true;
  int x = bit(left);
  for (unsigned b = left ^ (1u << x); b; b &= b - 1)
    for (unsigned c = b & (b - 1); c; c &= c - 1) {
      unsigned t = (1u << x) | (b & -b) | (c & -c);
      bool ok = true;
      for (auto g : groups)
        if (blocked[g | t]) {
          ok = false;
          break;
        }
      if (ok) {
        groups.push_back(t);
        if (extend(blocked, left ^ t, groups))
          return true;
        groups.pop_back();
      }
    }
  return false;
}
void markBothRotations(const Row &m, array<bool, 65536> &bad) {
  mark(m, bad);
  Row v;
  transform(m.begin(), m.end(), v.begin(), refl);
  mark(v, bad);
}
using Bits = unsigned __int128;
// Matchings with the same orbit mask have identical compatibility with other
// colors. Keep all variants for layout tests.
struct Bundle {
  uint64_t mask;
  vector<Row> variants;
  vector<Bits> wins;
  Bits common;
};
using Groups = array<vector<Bundle>, 5>;
struct Metrics {
  uint64_t orbitCovers = 0, models = 0, variantTests = 0, directTests = 0;
};
unsigned reflectSet(unsigned s) {
  unsigned out = 0;
  for (; s; s &= s - 1)
    out |= 1u << turn(bit(s));
  return out;
}
Groups groupRows() {
  Groups groups;
  for (int r = 0; r < 5; ++r) {
    map<uint64_t, vector<Row>> rows;
    for (auto &s : starters[r])
      rows[s.mask].push_back(s.m);
    for (auto &it : rows)
      groups[r].push_back({it.first, move(it.second), {}, 0});
  }
  return groups;
}
bool isOpen(const array<bool, 65536> &bad, const vector<unsigned> &blocks) {
  for (unsigned i = 0; i < blocks.size(); ++i)
    for (unsigned j = 0; j < i; ++j)
      if (bad[blocks[i] | blocks[j]])
        return false;
  return true;
}
// Sample only valid layouts; the direct search below handles every palette
// for which these tests are inconclusive.
struct Window {
  array<Bits, 65536> loses{};
  Bits full = 0;
  Window(const Bundle &head) {
    array<bool, 65536> fixed{};
    for (auto &m : fixedColors)
      mark(m, fixed);
    for (auto &m : head.variants)
      markBothRotations(m, fixed);
    mt19937 random(314159);
    array<int, 15> pts{};
    int n = 0;
    for (int v = 0; v < 16; ++v)
      if (v != target)
        pts[n++] = v;
    int found = 0;
    for (int trials = 0; trials < 12000 && found < 128; ++trials) {
      shuffle(pts.begin(), pts.end(), random);
      vector<unsigned> blocks = {1u << target};
      for (int j = 0; j < 15; j += 3)
        blocks.push_back((1u << pts[j]) | (1u << pts[j + 1]) |
                         (1u << pts[j + 2]));
      if (!isOpen(fixed, blocks))
        continue;
      Bits tag = Bits(1) << found++;
      full |= tag;
      for (int i = 0; i < 6; ++i)
        for (int j = 0; j < i; ++j) {
          unsigned t = blocks[i] | blocks[j];
          loses[t] |= tag;
          loses[reflectSet(t)] |= tag;
        }
    }
  }
  void evaluate(Bundle &b) const {
    b.wins.clear();
    b.common = full;
    for (auto &m : b.variants) {
      Bits lost = 0;
      visitClosed(m, [&](unsigned t) { lost |= loses[t]; });
      b.wins.push_back(full ^ lost);
      b.common &= full ^ lost;
    }
  }
};
bool checkActual(const array<const Row *, 5> &rows) {
  array<bool, 65536> bad{};
  array<bool, 65536> allEdges{};
  auto add = [&](const Row &m) {
    unsigned available = 65535;
    for (unsigned e : m) {
      assert((e & available) == e && !allEdges[e]);
      allEdges[e] = true;
      available ^= e;
    }
    assert(!available);
    mark(m, bad);
  };
  for (auto &m : fixedColors)
    add(m);
  for (auto p : rows) {
    add(*p);
    Row rot;
    transform(p->begin(), p->end(), rot.begin(), refl);
    add(rot);
  }
  vector<unsigned> blocks = {1u << target};
  return extend(bad, 65535 ^ (1u << target), blocks);
}
// If one layout already works for every choice in the remaining bundles,
// all these palettes are covered at once. Otherwise enumerate the variants.
bool assign(int r, Bits passed, const array<Bundle *, 5> &bs,
            const array<Bits, 6> &suffix, array<const Row *, 5> &rows,
            Metrics &s) {
  if (passed & suffix[r])
    return true;
  if (r == 5) {
    ++s.directTests;
    return checkActual(rows);
  }
  auto &b = *bs[r];
  for (unsigned h = 0; h < b.variants.size(); ++h) {
    rows[r] = &b.variants[h];
    if (!assign(r + 1, passed & b.wins[h], bs, suffix, rows, s))
      return false;
  }
  return true;
}
// For each first-ring orbit mask, complete the other four rings by joining
// pairs whose used orbits are complementary.
bool verify(Groups &groups, unsigned headId, Metrics &s) {
  Bundle &h = groups[0][headId];
  Window w(h);
  array<vector<Bundle *>, 4> left;
  w.evaluate(h);
  for (int i = 0; i < 4; ++i)
    for (auto &b : groups[i + 1])
      if (!(b.mask & h.mask)) {
        w.evaluate(b);
        left[i].push_back(&b);
      }
  unordered_map<uint64_t, vector<uint32_t>> right;
  for (unsigned i = 0; i < left[2].size(); ++i)
    for (unsigned j = 0; j < left[3].size(); ++j)
      if (!(left[2][i]->mask & left[3][j]->mask))
        right[left[2][i]->mask | left[3][j]->mask].push_back((i << 16) | j);
  for (auto a : left[0])
    for (auto b : left[1]) {
      if (a->mask & b->mask)
        continue;
      auto it =
          right.find(((uint64_t(1) << 40) - 1) ^ (h.mask | a->mask | b->mask));
      if (it == right.end())
        continue;
      Bits partial = h.common & a->common & b->common;
      for (auto pair : it->second) {
        Bundle *c = left[2][pair >> 16], *d = left[3][pair & 65535];
        ++s.orbitCovers;
        s.models += uint64_t(h.variants.size()) * a->variants.size() *
                    b->variants.size() * c->variants.size() *
                    d->variants.size();
        if (partial & c->common & d->common)
          continue;
        ++s.variantTests;
        array<Bundle *, 5> bs = {&h, a, b, c, d};
        array<Bits, 6> suffix{};
        suffix[5] = w.full;
        for (int i = 4; i >= 0; --i)
          suffix[i] = suffix[i + 1] & bs[i]->common;
        array<const Row *, 5> rows{};
        if (!assign(0, w.full, bs, suffix, rows, s)) {
          for (auto row : rows) {
            for (auto e : *row)
              cout << e << " ";
            cout << "\n";
          }
          return false;
        }
      }
    }
  return true;
}

bool parse(const char *s, int &n) {
  const char *end = s + strlen(s);
  auto result = from_chars(s, end, n);
  return result.ec == errc{} && result.ptr == end && n >= 0;
}
int main(int argc, char **argv) {
  if (argc != 5 && argc != 6) {
    cerr << "Usage: " << argv[0]
         << " FRAMES FIRST LAST SINGLETON [head-count]\n";
    return 2;
  }
  int first = 0, last = 0, heads = 0;
  if (!parse(argv[2], first) || !parse(argv[3], last) ||
      !parse(argv[4], target) || first > last || last >= 140 ||
      (target != 5 && (target < 6 || target > 14 || target % 2)) ||
      (argc == 6 && (!parse(argv[5], heads) || !heads)))
    return 2;
  ifstream file(argv[1]);
  vector<array<int, 5>> frames;
  array<int, 5> entry{};
  while (file >> entry[0]) {
    for (int i = 1; i < 5; ++i)
      if (!(file >> entry[i]))
        return 2;
    for (int v : entry)
      if (v < 0 || v >= 12)
        return 2;
    frames.push_back(entry);
  }
  if (!file.eof() || (frames.size() != 140 && !(target == 6 && frames.size() == 108)) ||
      last >= int(frames.size()))
    return 2;
  for (int index = first; index <= last; ++index) {
    init(frames[index]);
    auto groups = groupRows();
    Metrics stats;
    for (const auto &ring : groups) {
      assert(ring.size() == 2160);
      for (const auto &bundle : ring)
        assert(bundle.variants.size() == 4);
    }
    int end = argc == 6 ? heads : int(groups[0].size());
    if (end > int(groups[0].size()))
      return 2;
    for (int h = 0; h < end; ++h)
      if (!verify(groups, h, stats)) {
        cerr << "Unresolved palette in frame " << index << " head " << h
             << " singleton " << target << "\n";
        return 1;
      }
    cout << "frame " << index << ", singleton " << target << ", first bundles "
         << end << ", orbit covers " << stats.orbitCovers << ", labeled models "
         << stats.models << ", covers needing individual variants "
         << stats.variantTests << ", direct partitions " << stats.directTests
         << endl;
  }
}
