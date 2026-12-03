// The order-three permutation rotates five rings of three and fixes point 15.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Mask = uint16_t;
using Matching = array<Mask, 8>;
using Layout = array<Mask, 6>;
using Window = unsigned __int128;
using Key = uint32_t;
constexpr Mask root = 1u << 15;
constexpr unsigned rotations = 3;
constexpr Window allLayouts = (Window(1) << 91) - 1;
struct Starter {
  uint64_t orbits;
  Matching edges;
  Window lost;
};
struct Candidate {
  Key orbits;
  Window lost;
  const Matching *edges;
};
int orbit[16][16];
array<Window, 65536> blockers{};
vector<Layout> invariant;
array<vector<Starter>, 5> decks;
vector<Matching> heavy;
int pop(unsigned mask) { return __builtin_popcount(mask); }
int size(Window mask) {
  return __builtin_popcountll(uint64_t(mask)) +
         __builtin_popcountll(uint64_t(mask >> 64));
}
int bit(unsigned mask) { return __builtin_ctz(mask); }
Mask point(int i) { return Mask(1u << i); }
int rotate(int v, int by) {
  return v == 15 ? 15 : 3 * (v / 3) + (v % 3 + by) % 3;
}
Mask rotateEdge(Mask e, int by) {
  int a = bit(e), b = bit(e ^ point(a));
  return point(rotate(a, by)) | point(rotate(b, by));
}
template <class F> void closedCuts(const Matching &m, F add) {
  for (int i = 0; i < 8; ++i)
    for (int j = 0; j < i; ++j) {
      Mask pair = m[i] | m[j];
      add(pair);
      for (int k = 0; k < j; ++k)
        add(pair | m[k]);
    }
}
Window loss(const Matching &m) {
  Window result = 0;
  closedCuts(m, [&](Mask s) { result |= blockers[s]; });
  return result;
}
void buildLayouts() {
  Layout l{};
  for (int r = 0; r < 5; ++r)
    l[r] = 7u << (3 * r);
  l[5] = root;
  invariant.push_back(l);
  for (int a = 0; a < 5; ++a)
    for (int b = a + 1; b < 5; ++b)
      for (int c = b + 1; c < 5; ++c)
        for (int d = 0; d < 3; ++d)
          for (int e = 0; e < 3; ++e) {
            Layout other{};
            for (int i = 0; i < 3; ++i)
              other[i] = point(3 * a + i) | point(3 * b + (i + d) % 3) |
                         point(3 * c + (i + e) % 3);
            int n = 3;
            for (int r = 0; r < 5; ++r)
              if (r != a && r != b && r != c)
                other[n++] = l[r];
            other[5] = root;
            invariant.push_back(other);
          }
  assert(invariant.size() == 91);
  for (int k = 0; k < 91; ++k)
    for (int i = 0; i < 6; ++i)
      for (int j = 0; j < i; ++j)
        blockers[invariant[k][i] | invariant[k][j]] |= Window(1) << k;
}
void buildOrbits() {
  for (auto &row : orbit)
    fill(begin(row), end(row), -1);
  int n = 0;
  for (int a = 0; a < 15; ++a)
    for (int b = a + 1; b < 16; ++b)
      if (orbit[a][b] < 0) {
        for (int i = 0; i < 3; ++i) {
          int x = rotate(a, i), y = rotate(b, i);
          orbit[x][y] = orbit[y][x] = n;
        }
        ++n;
      }
  assert(n == 40);
}
void generate(int r, unsigned free, uint64_t used, Matching &m, int n) {
  if (!free) {
    assert(n == 8);
    decks[r].push_back({used, m, loss(m)});
    return;
  }
  int a = bit(free);
  for (unsigned bs = free ^ point(a); bs; bs &= bs - 1) {
    int b = bit(bs);
    uint64_t ob = uint64_t(1) << orbit[a][b];
    if (used & ob)
      continue;
    m[n] = point(a) | point(b);
    generate(r, free ^ m[n], used | ob, m, n + 1);
  }
}
void heavyReps() {
  set<Matching> seen;
  for (const Starter &s : decks[0]) {
    if (size(s.lost) < 19)
      continue;
    Matching ordered = s.edges;
    sort(ordered.begin(), ordered.end());
    if (seen.count(ordered))
      continue;
    heavy.push_back(ordered);
    array<int, 4> perm = {1, 2, 3, 4};
    do {
      for (int shifts = 0; shifts < 81; ++shifts)
        for (int sign = 1; sign <= 2; ++sign) {
          int map[16] = {};
          map[15] = 15;
          int code = shifts;
          for (int r = 0; r < 5; ++r) {
            int shift = r ? code % 3 : 0;
            if (r)
              code /= 3;
            for (int j = 0; j < 3; ++j)
              map[3 * r + j] =
                  3 * (r ? perm[r - 1] : 0) + (sign * j + shift) % 3;
          }
          Matching t{};
          for (int i = 0; i < 8; ++i) {
            int a = bit(ordered[i]), b = bit(ordered[i] ^ point(a));
            t[i] = point(map[a]) | point(map[b]);
          }
          sort(t.begin(), t.end());
          seen.insert(t);
        }
    } while (next_permutation(perm.begin(), perm.end()));
  }
  assert(heavy.size() == 15 && seen.size() == 9342);
}
uint64_t orbitMask(const Matching &m) {
  uint64_t u = 0;
  for (auto e : m) {
    int a = bit(e), b = bit(e ^ point(a));
    u |= uint64_t(1) << orbit[a][b];
  }
  assert(__builtin_popcountll(u) == 8);
  return u;
}
bool extendLayout(const array<bool, 65536> &closed, unsigned free, Layout &l,
                  int count) {
  if (!free)
    return true;
  int a = bit(free);
  unsigned rest = free ^ point(a);
  for (unsigned bs = rest; bs; bs &= bs - 1) {
    int b = bit(bs);
    for (unsigned cs = bs & (bs - 1); cs; cs &= cs - 1) {
      int c = bit(cs);
      Mask t = point(a) | point(b) | point(c);
      bool ok = true;
      for (int i = 0; i < count; ++i)
        if (closed[l[i] | t]) {
          ok = false;
          break;
        }
      if (ok) {
        l[count] = t;
        if (extendLayout(closed, free ^ t, l, count + 1))
          return true;
      }
    }
  }
  return false;
}
// Check the graphs of all rotated colors when adding an ordinary layout to the
// menu.
bool blocks(const Matching &m, const array<bool, 65536> &cuts) {
  bool result = false;
  closedCuts(m, [&](Mask s) {
    if (cuts[s])
      result = true;
  });
  return result;
}
struct Search {
  array<vector<Candidate>, 4> candidates;
  Window required;
  uint64_t checked = 0, invariantSurvivors = 0, direct = 0;
  // Bit k of a row records that the matching blocks extra layout k, allowing
  // rotation.
  array<vector<uint64_t>, 4> extra;
  unsigned extraCount = 0;
  Matching head;
  Key whole = (Key(1) << 28) - 1;
  explicit Search(const Matching &m) : required(allLayouts ^ loss(m)), head(m) {
    const int maxLoss = size(loss(m));
    uint64_t used = orbitMask(m);
    for (int r = 1; r < 5; ++r)
      used |= uint64_t(1) << orbit[3 * r][15];
    assert(__builtin_popcountll(used) == 12);
    array<Key, 40> code{};
    int n = 0;
    for (int i = 0; i < 40; ++i)
      if (!(used >> i & 1))
        code[i] = Key(1) << n++;
    assert(n == 28);
    for (int r = 1; r < 5; ++r) {
      uint64_t anchor = uint64_t(1) << orbit[3 * r][15];
      for (const Starter &s : decks[r])
        if (!(s.orbits & (used ^ anchor)) && size(s.lost) <= maxLoss) {
          Key key = 0;
          for (uint64_t b = s.orbits ^ anchor; b; b &= b - 1)
            key |= code[__builtin_ctzll(b)];
          assert(pop(key) == 7);
          candidates[r - 1].push_back({key, required & s.lost, &s.edges});
        }
      assert(candidates[r - 1].size() < 65536);
      extra[r - 1].resize(candidates[r - 1].size());
    }
  }
  void remember(const Layout &l) {
    if (extraCount >= 64)
      return;
    array<bool, 65536> cuts{};
    for (int a = 0; a < 6; ++a)
      for (int b = 0; b < a; ++b) {
        Mask s = l[a] | l[b];
        for (int k = 0; k < 3; ++k) {
          Mask u = 0;
          for (unsigned v = s; v; v &= v - 1)
            u |= point(rotate(bit(v), k));
          cuts[u] = true;
        }
      }
    assert(!blocks(head, cuts));
    for (int r = 0; r < 4; ++r)
      for (unsigned i = 0; i < candidates[r].size(); ++i)
        if (blocks(*candidates[r][i].edges, cuts))
          extra[r][i] |= uint64_t(1) << extraCount;
    ++extraCount;
  }
  bool resolves(array<unsigned, 4> ids) {
    uint64_t blocked = 0;
    for (int r = 0; r < 4; ++r)
      blocked |= extra[r][ids[r]];
    if (extraCount < 64)
      blocked |= ~((uint64_t(1) << extraCount) - 1);
    if (~blocked)
      return true;
    ++direct;
    array<bool, 65536> closed{};
    array<bool, 65536> edges{};
    for (int r = -1; r < 4; ++r)
      for (int k = 0; k < 3; ++k) {
        Matching row = (r < 0 ? head : *candidates[r][ids[r]].edges);
        unsigned free = 65535;
        for (auto &e : row) {
          e = rotateEdge(e, k);
          assert(!edges[e] && (e & free) == e);
          edges[e] = true;
          free ^= e;
        }
        assert(!free);
        closedCuts(row, [&](Mask s) { closed[s] = true; });
      }
    Layout layout{root};
    if (extendLayout(closed, 32767, layout, 1)) {
      remember(layout);
      return true;
    }
    puts("Residual factorization, one eight-edge matching per orbit:");
    for (int r = -1; r < 4; ++r) {
      for (auto e : (r < 0 ? head : *candidates[r][ids[r]].edges))
        printf(" %u", unsigned(e));
      puts("");
    }
    return false;
  }
  // Equal high words encode complementary edge-orbit sets. The low word
  // stores both starter indices, preserving every labeled choice of edges.
  vector<uint64_t> pairTable(int first, bool complement) const {
    vector<uint64_t> table;
    for (unsigned i = 0; i < candidates[first].size(); ++i)
      for (unsigned j = 0; j < candidates[first + 1].size(); ++j) {
        Key a = candidates[first][i].orbits,
            b = candidates[first + 1][j].orbits;
        if (a & b)
          continue;
        Key key = complement ? whole ^ (a | b) : a | b;
        table.push_back(uint64_t(key) << 32 | uint64_t(i) << 16 | j);
      }
    sort(table.begin(), table.end());
    return table;
  }
  Window pairLoss(int first, uint64_t code) const {
    return candidates[first][(code >> 16) & 65535].lost |
           candidates[first + 1][code & 65535].lost;
  }
  bool run() {
    auto left = pairTable(0, true), right = pairTable(2, false);
    printf("left pairs %zu, right pairs %zu\n", left.size(), right.size());
    fflush(stdout);
    size_t l = 0, r = 0;
    while (l < left.size() && r < right.size()) {
      uint64_t lk = left[l] >> 32, rk = right[r] >> 32;
      if (lk < rk) {
        ++l;
        continue;
      }
      if (rk < lk) {
        ++r;
        continue;
      }
      size_t le = l + 1, re = r + 1;
      while (le < left.size() && left[le] >> 32 == lk)
        ++le;
      Window possible = pairLoss(2, right[r]);
      while (re < right.size() && right[re] >> 32 == rk) {
        possible |= pairLoss(2, right[re]);
        ++re;
      }
      checked += uint64_t(le - l) * (re - r);
      for (; l < le; ++l) {
        Window need = required & ~pairLoss(0, left[l]);
        if (need & ~possible)
          continue;
        unsigned a = (left[l] >> 16) & 65535, b = left[l] & 65535;
        for (size_t j = r; j < re; ++j) {
          if (need & ~pairLoss(2, right[j]))
            continue;
          ++invariantSurvivors;
          if (!resolves({a, b, unsigned((right[j] >> 16) & 65535),
                         unsigned(right[j] & 65535)}))
            return false;
        }
      }
      r = re;
    }
    return true;
  }
};
// The usual cyclic factorization of Z/15 plus a point at infinity, with
// rotation x -> x+5. Check the pair keys and the direct and cached layout
// paths.
void cyclicTest() {
  array<Matching, 5> rows;
  auto name = [](int v) { return 3 * (v % 5) + v / 5; };
  for (int r = 0; r < 5; ++r) {
    rows[r][0] = root | point(name(r));
    int n = 1;
    for (int a = 0; a < 15; ++a)
      for (int b = a + 1; b < 15; ++b)
        if ((a + b) % 15 == 2 * r % 15)
          rows[r][n++] = point(name(a)) | point(name(b));
    assert(n == 8);
    sort(rows[r].begin(), rows[r].end());
    assert(size(loss(rows[r])) == 55);
  }
  Search test(rows[0]);
  array<unsigned, 4> ids{};
  Key covered = 0;
  for (int r = 0; r < 4; ++r) {
    bool found = false;
    for (unsigned i = 0; i < test.candidates[r].size(); ++i) {
      Matching ordered = *test.candidates[r][i].edges;
      sort(ordered.begin(), ordered.end());
      if (ordered == rows[r + 1]) {
        ids[r] = i;
        Key key = test.candidates[r][i].orbits;
        assert(!(covered & key));
        covered |= key;
        found = true;
        break;
      }
    }
    assert(found);
  }
  assert(covered == test.whole);
  assert(test.resolves(ids) && test.direct == 1 && test.extraCount == 1);
  assert(test.resolves(ids) && test.direct == 1);
  puts("Checked cyclic factorization, complementary orbit sets, and direct and "
       "cached partitions.");
}
int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "Usage: %s counts|sample|0..14\n", argv[0]);
    return 2;
  }
  buildLayouts();
  buildOrbits();
  for (int r = 0; r < 5; ++r) {
    Matching m{};
    m[0] = root | point(3 * r);
    generate(r, 32767 ^ point(3 * r), uint64_t(1) << orbit[3 * r][15], m, 1);
    assert(decks[r].size() == 83538);
  }
  heavyReps();
  if (string(argv[1]) == "sample") {
    cyclicTest();
    return 0;
  }
  if (string(argv[1]) == "counts") {
    printf("83538 starters per ring, 9342 heavy, %zu representatives; losses:",
           heavy.size());
    for (auto &m : heavy)
      printf(" %d", size(loss(m)));
    puts("");
    return 0;
  }
  char *tail = nullptr;
  long r = strtol(argv[1], &tail, 10);
  if (!*argv[1] || *tail || r < 0 || r >= long(heavy.size()))
    return 2;
  Search s(heavy[r]);
  printf("representative %ld, losses %d, candidate counts", r,
         size(loss(heavy[r])));
  for (auto &v : s.candidates)
    printf(" %zu", v.size());
  puts("");
  fflush(stdout);
  bool ok = s.run();
  printf("proper models %llu, surviving invariant layouts test %llu, direct "
         "layout searches %llu, extra layouts %u\n",
         (unsigned long long)s.checked,
         (unsigned long long)s.invariantSurvivors, (unsigned long long)s.direct,
         s.extraCount);
  return ok ? 0 : 1;
}
