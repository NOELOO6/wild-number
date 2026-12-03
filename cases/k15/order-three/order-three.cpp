// An order-three symmetry of K15, with its fixed auxiliary vertex at 15.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <set>

#include <string>
#include <vector>
using namespace std;

using Mask = uint16_t;
using Matching = array<Mask, 8>;
using Layout = array<Mask, 6>;
using Window = unsigned __int128;
using Key = uint32_t;
constexpr Mask root = 1u << 15;
int rings = 5;
int omitted = 15;
int orbitCount = 0;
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
  return v >= 3 * rings ? v : 3 * (v / 3) + (v % 3 + by) % 3;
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
  orbitCount = n;
  assert(n == (rings == 5 ? 40 : 44));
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
void firstRingReps(bool needHeavy) {
  set<Matching> seen;
  for (const Starter &s : decks[0]) {
    if (needHeavy && size(s.lost) < 19)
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
  if (needHeavy)
    assert(heavy.size() == 15 && seen.size() == 9342);
  else
    assert(heavy.size() == 44 && seen.size() == decks[0].size());
}
uint64_t orbitMask(const Matching &m) {
  uint64_t u = 0;
  for (auto e : m) {
    int a = bit(e), b = bit(e ^ point(a));
    u |= uint64_t(1) << orbit[a][b];
  }

  return u;
}
bool extendLayout(const array<bool, 65536> &closed, unsigned free, Layout &l,
                  int count) {
  if (count >= int(l.size()))
    return count == int(l.size()) && free == 0;
  if (!free)
    return false;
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
        l.at(count) = t;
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
using MovingRow = array<Mask, 6>;
using Frame = array<MovingRow, 3>;
vector<Frame> fixedReps;
array<Matching, 3> fixedMatches(const Frame &frame) {
  array<Matching, 3> rows{};
  for (int t = 0; t < 3; ++t) {
    copy(frame[t].begin(), frame[t].end(), rows[t].begin());
    rows[t][6] = root | point(12 + t);
    rows[t][7] = Mask(0xf000 ^ rows[t][6]);
  }
  return rows;
}
void fixedFrames(bool pinRing) {
  // An invariant color interchanges two pairs of the four moving rings.
  vector<MovingRow> options;
  for (int b = 1; b < 4; ++b) {
    vector<int> rest;
    for (int r = 1; r < 4; ++r)
      if (r != b)
        rest.push_back(r);
    for (int d = 0; d < 3; ++d)
      for (int h = 0; h < 3; ++h) {
        MovingRow m{};
        for (int i = 0; i < 3; ++i) {
          m[i] = point(i) | point(3 * b + (i + d) % 3);
          m[i + 3] = point(3 * rest[0] + i) | point(3 * rest[1] + (i + h) % 3);
        }
        sort(m.begin(), m.end());
        options.push_back(m);
      }
  }
  sort(options.begin(), options.end());
  set<Frame> seen;
  unsigned count = 0;
  for (int a = 0; a < 27; ++a)
    for (int b = a + 1; b < 27; ++b)
      for (int c = b + 1; c < 27; ++c) {
        Frame f = {options[a], options[b], options[c]};
        set<Mask> edges;
        for (auto &m : f)
          edges.insert(m.begin(), m.end());
        if (edges.size() != 18)
          continue;
        ++count;
        if (seen.count(f))
          continue;
        fixedReps.push_back(f);
        array<int, 4> perm = {0, 1, 2, 3};
        do {
          if (pinRing && perm[0] != 0)
            continue;
          for (int s = 0; s < 27; ++s)
            for (int sign = 1; sign <= 2; ++sign) {
              int map[12], k = s;
              for (int i = 0; i < 4; ++i) {
                int shift = i ? k % 3 : 0;
                if (i)
                  k /= 3;
                for (int j = 0; j < 3; ++j)
                  map[3 * i + j] = 3 * perm[i] + (sign * j + shift) % 3;
              }
              Frame g = f;
              for (auto &m : g) {
                for (auto &e : m) {
                  int x = bit(e), y = bit(e ^ point(x));
                  e = point(map[x]) | point(map[y]);
                }
                sort(m.begin(), m.end());
              }
              sort(g.begin(), g.end());
              seen.insert(g);
            }
        } while (next_permutation(perm.begin(), perm.end()));
      }
  assert(count == 1719 && seen.size() == count &&
         fixedReps.size() == (pinRing ? 11 : 9));
}
Mask turnSet(Mask s, int k) {
  Mask z = 0;
  for (unsigned vs = s; vs; vs &= vs - 1)
    z |= point(rotate(bit(vs), k));
  return z;
}
void fixedMenus(const array<Matching, 3> &fixed) {
  // The finite list speeds up the calculation. A direct exhaustive partition
  // search follows for any coloring missed by the list.
  array<bool, 65536> closed{};
  for (auto &m : fixed)
    closedCuts(m, [&](Mask s) { closed[s] = true; });
  array<int, 15> pts{};
  int pi = 0;
  for (int v = 0; v < 16; ++v)
    if (v != omitted)
      pts[pi++] = v;
  assert(pi == 15);
  mt19937 rng(319431);
  set<Layout> seen;
  while (seen.size() < 91) {
    shuffle(pts.begin(), pts.end(), rng);
    Layout l{};
    l[5] = point(omitted);
    for (int i = 0; i < 5; ++i)
      l[i] = point(pts[3 * i]) | point(pts[3 * i + 1]) | point(pts[3 * i + 2]);
    sort(l.begin(), l.begin() + 5);
    bool good = true;
    for (int i = 0; i < 6; ++i)
      for (int j = 0; j < i; ++j)
        if (closed[l[i] | l[j]])
          good = false;
    if (!good || !seen.insert(l).second)
      continue;
    unsigned k = seen.size() - 1;
    for (int i = 0; i < 6; ++i)
      for (int j = 0; j < i; ++j)
        for (int d = 0; d < 3; ++d)
          blockers[turnSet(l[i] | l[j], d)] |= Window(1) << k;
  }
}
array<Matching, 3> turns(const Matching &m) {
  array<Matching, 3> result{};
  for (int d = 0; d < 3; ++d)
    for (int e = 0; e < 8; ++e)
      result[d][e] = rotateEdge(m[e], d);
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
  array<Matching, 3> fixed;
  Key whole = (Key(1) << 28) - 1;
  explicit Search(const Matching &m) : Search(turns(m), 1, size(loss(m))) {}
  Search(const array<Matching, 3> &fixedRows, int ringStart, int maxLoss)
      : required(allLayouts), fixed(fixedRows) {
    uint64_t used = 0;
    for (auto &m : fixed) {
      used |= orbitMask(m);
      required &= ~loss(m);
    }
    for (int r = ringStart; r < ringStart + 4; ++r)
      used |= uint64_t(1) << orbit[3 * r][15];
    assert(orbitCount - __builtin_popcountll(used) == 28);
    array<Key, 44> code{};
    int n = 0;
    for (int i = 0; i < orbitCount; ++i)
      if (!(used >> i & 1))
        code[i] = Key(1) << n++;
    assert(n == 28);
    for (int r = ringStart; r < ringStart + 4; ++r) {
      uint64_t anchor = uint64_t(1) << orbit[3 * r][15];
      for (const Starter &s : decks[r])
        if (!(s.orbits & (used ^ anchor)) && size(s.lost) <= maxLoss) {
          Key key = 0;
          for (uint64_t b = s.orbits ^ anchor; b; b &= b - 1)
            key |= code[__builtin_ctzll(b)];
          assert(pop(key) == 7);
          candidates[r - ringStart].push_back(
              {key, required & s.lost, &s.edges});
        }
      assert(candidates[r - ringStart].size() < 65536);
      extra[r - ringStart].resize(candidates[r - ringStart].size());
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
          cuts[turnSet(s, k)] = true;
        }
      }
    for (auto &m : fixed)
      assert(!blocks(m, cuts));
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
    auto add = [&](const Matching &row) {
      unsigned free = 65535;
      for (auto e : row) {
        assert(!edges[e] && (e & free) == e);
        edges[e] = true;
        free ^= e;
      }
      assert(!free);
      closedCuts(row, [&](Mask s) { closed[s] = true; });
    };
    for (auto &m : fixed)
      add(m);
    for (int r = 0; r < 4; ++r)
      for (auto &m : turns(*candidates[r][ids[r]].edges))
        add(m);
    Layout layout{point(omitted)};
    if (extendLayout(closed, 65535 ^ point(omitted), layout, 1)) {
      remember(layout);
      return true;
    }
    puts("Residual factorization, three fixed matchings then four orbit "
         "representatives:");
    auto show = [](const Matching &m) {
      for (auto e : m)
        printf(" %u", unsigned(e));
      puts("");
    };
    for (auto &m : fixed)
      show(m);
    for (int r = 0; r < 4; ++r)
      show(*candidates[r][ids[r]].edges);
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
void buildDecks();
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
    if (omitted == 15)
      assert(size(loss(rows[r])) == 55);
  }
  if (omitted != 15) {
    fixedMenus(turns(rows[0]));
    buildDecks();
  }
  Search test(turns(rows[0]), 1, omitted == 15 ? 55 : 91);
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
void binaryTest() {
  // Identify the four fixed points with F2^2, and permute the other three
  // cosets.
  array<int, 16> label{};
  for (int v = 0; v < 16; ++v)
    label[v] = v < 12 ? (v / 3) | ((v % 3 + 1) << 2) : v - 12;
  auto row = [&](int d) {
    Matching m{};
    int n = 0;
    for (int a = 0; a < 16; ++a)
      for (int b = a + 1; b < 16; ++b)
        if ((label[a] ^ label[b]) == d)
          m[n++] = point(a) | point(b);
    assert(n == 8);
    sort(m.begin(), m.end());
    return m;
  };
  array<Matching, 3> fixed = {row(1), row(2), row(3)};
  fixedMenus(fixed);
  buildDecks();
  Search s(fixed, 0, 91);
  array<unsigned, 4> ids{};
  Key covered = 0;
  for (int r = 0; r < 4; ++r) {
    auto m = row(label[15] ^ label[3 * r]);
    bool found = false;
    for (unsigned i = 0; i < s.candidates[r].size(); ++i) {
      auto c = *s.candidates[r][i].edges;
      sort(c.begin(), c.end());
      if (c == m) {
        ids[r] = i;
        auto k = s.candidates[r][i].orbits;
        assert(!(covered & k));
        covered |= k;
        found = true;
        break;
      }
    }
    assert(found);
  }
  assert(covered == s.whole && s.required == allLayouts);
  assert(s.resolves(ids) && s.direct == 1 && s.extraCount == 1);
  assert(s.resolves(ids) && s.direct == 1);
  puts("Checked the binary factorization, four fixed points and all rotated "
       "cut tests.");
}
void buildDecks() {
  for (int r = 0; r < rings; ++r) {
    Matching m{};
    m[0] = root | point(3 * r);
    generate(r, 32767 ^ point(3 * r), uint64_t(1) << orbit[3 * r][15], m, 1);
  }
}
int main(int argc, char **argv) {
  if ((argc != 3 && argc != 4) ||
      (string(argv[1]) != "five" && string(argv[1]) != "four") ||
      (argc == 4 && string(argv[3]) != "moved")) {
    fprintf(stderr,
            "Usage: %s five|four counts|sample|representative [moved]\n",
            argv[0]);
    return 2;
  }
  rings = string(argv[1]) == "five" ? 5 : 4;
  const bool moved = argc == 4;
  omitted = moved ? 0 : 15;
  buildOrbits();
  if (rings == 5) {
    if (!moved)
      buildLayouts();
    buildDecks();
    for (auto &d : decks)
      assert(d.size() == 83538);
    firstRingReps(!moved);
  } else
    fixedFrames(moved);
  if (string(argv[2]) == "counts") {
    if (rings == 5 && !moved) {
      printf(
          "83538 starters per ring, 9342 heavy, %zu representatives; losses:",
          heavy.size());
      for (auto &m : heavy)
        printf(" %d", size(loss(m)));
      puts("");
    } else if (rings == 5)
      printf("83538 starters for the prescribed moving vertex, %zu classes\n",
             heavy.size());
    else
      printf("1719 fixed matching triples, %zu symmetry representatives\n",
             fixedReps.size());
    return 0;
  }
  if (string(argv[2]) == "sample") {
    if (rings == 5) {
      if (moved) {
        // The cyclic example uses noninvariant layouts when its deleted point
        // moves.
        for (auto &d : decks)
          d.clear();
      }
      cyclicTest();
    } else
      binaryTest();
    return 0;
  }
  char *tail = nullptr;
  long r = strtol(argv[2], &tail, 10);
  long count = rings == 5 ? long(heavy.size()) : long(fixedReps.size());
  if (!*argv[2] || *tail || r < 0 || r >= count)
    return 2;
  array<Matching, 3> base =
      rings == 5 ? turns(heavy[r]) : fixedMatches(fixedReps[r]);
  if (rings == 4 || moved) {
    fixedMenus(base);
    for (auto &d : decks)
      d.clear();
    buildDecks();
  }
  int cap = rings == 5 && !moved ? size(loss(heavy[r])) : 91;
  Search s(base, rings == 5 ? 1 : 0, cap);
  printf("rings %d, deleted vertex %d, representative %ld, remaining layout "
         "tests %d, candidate counts",
         rings, omitted, r, size(s.required));
  for (auto &v : s.candidates)
    printf(" %zu", v.size());
  puts("");
  fflush(stdout);
  bool ok = s.run();
  printf("proper models %llu, surviving initial layouts test %llu, direct "
         "layout searches %llu, extra layouts %u\n",
         (unsigned long long)s.checked,
         (unsigned long long)s.invariantSurvivors, (unsigned long long)s.direct,
         s.extraCount);
  return ok ? 0 : 1;
}
