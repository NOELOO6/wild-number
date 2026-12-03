#include "../order-four/matching-orbits.hpp"
#include <fstream>
using Word = uint64_t;
unsigned mirror(unsigned e) {
  return (e & 3) | ((e & 0x5554u) << 1) | ((e & 0xaaa8u) >> 1);
}
int orbit(int a, int b) {
  assert(a >= 2 && b >= 2);
  int i = a / 2 - 1, j = b / 2 - 1;
  if (i > j)
    swap(i, j);
  assert(i != j);
  return 2 * (j * (j - 1) / 2 + i) + ((a ^ b) & 1);
}
// Generate every possible representative of a pair of exchanged colors.
// An exterior edge and its reflection share one orbit and cannot occupy the
// same row.
struct Pool {
  unordered_map<Word, vector<Row>> variants;
  void rows(unsigned free, int used, Word mask, Row &row) {
    if (!free) {
      assert(used == 8);
      variants[mask].push_back(row);
      return;
    }
    int a = first(free);
    for (unsigned ys = free ^ (1u << a); ys; ys &= ys - 1) {
      int b = first(ys);
      if ((a ^ b) == 1)
        continue;
      auto mark = Word(1) << orbit(a, b);
      if (mark & mask)
        continue;
      unsigned e = edge(a, b);
      row.at(used) = e;
      rows(free ^ e, used + 1, mask | mark, row);
    }
  }
  Pool(int i, int target) {
    Row r{};
    r[0] = edge(0, 2 + 2 * i);
    r[1] = edge(1, target);
    assert(!(r[0] & r[1]));
    rows(65535 ^ r[0] ^ r[1], 2, 0, r);
  }
};
using Bad = array<bool, 65536>;
void markClosed(const Row &r, Bad &bad) {
  closed(r, [&](unsigned s) { bad[s] = true; });
}
bool works(const Bad &bad, int root) {
  array<unsigned, 6> blocks{1u << root};
  return partition(bad, 65535 ^ blocks[0], blocks, 1);
}
using Support = uint32_t;
int ix(int a, int b) {
  if (a > b)
    swap(a, b);
  assert(a < b);
  return b * (b - 1) / 2 + a;
}
Support pairBit(int a, int b) { return 1u << ix(a, b); }
Support triangle(int a, int b, int c) {
  return pairBit(a, b) | pairBit(a, c) | pairBit(b, c);
}
bool containsTriangle(Support s) {
  for (int a = 2; a < 7; ++a)
    for (int b = 1; b < a; ++b)
      for (int c = 0; c < b; ++c) {
        auto t = triangle(a, b, c);
        if ((s & t) == t)
          return true;
      }
  return false;
}
void intersect(Scores &a, const Scores &b) { a = meet(a, b); }
Row fixedRow() {
  Row row;
  for (int i = 0; i < 8; ++i)
    row[i] = edge(2 * i, 2 * i + 1);
  return row;
}
struct Witnesses {
  vector<Scores> loses;
  int root;
  explicit Witnesses(int r) : loses(65536), root(r) {
    Bad fixed{};
    markClosed(fixedRow(), fixed);
    mt19937 rng(817341);
    array<int, 15> pts;
    int k = 0;
    for (int v = 0; v < 16; ++v)
      if (v != r)
        pts[k++] = v;
    for (int i = 0; i < 512;) {
      shuffle(pts.begin(), pts.end(), rng);
      array<unsigned, 6> b{1u << r};
      for (int j = 0; j < 15; ++j)
        b[1 + j / 3] |= 1u << pts[j];
      array<unsigned, 15> cuts;
      int size = 0;
      bool ok = true;
      for (int j = 1; j < 6; ++j)
        for (int h = 0; h < j; ++h) {
          unsigned c = b[j] | b[h];
          cuts[size++] = c;
          ok &= !fixed[c];
        }
      if (!ok)
        continue;
      for (auto c : cuts) {
        auto mask = Bits(1) << (i % 128);
        loses[c][i / 128] |= mask;
        loses[mirror(c)][i / 128] |= mask;
      }
      ++i;
    }
  }
  Scores wins(const Row &r) const {
    Scores ret = ones();
    closed(r, [&](unsigned cut) {
      for (int w = 0; w < windows; ++w)
        ret[w] &= ~loses[cut][w];
    });
    return ret;
  }
};
struct Variant {
  Row r;
  Scores good;
};
struct Phase {
  Word edges;
  Scores good = ones();
  vector<Variant> actual;
};
struct Shape {
  Support edges;
  bool triangleFree;
  Scores good = ones();
  vector<Phase> phases;
};
struct Checker {
  Witnesses list;
  array<vector<Shape>, 7> optionsByColor;
  array<int, 7> order{};
  array<const Shape *, 7> deck{};
  int exceptions;
  uint64_t covers = 0, refined = 0, leaves = 0, individual = 0, direct = 0;
  Checker(const array<int, 7> &targets, int root, int k)
      : list(root), exceptions(k) {
    for (int c = 0; c < 7; ++c) {
      order[c] = c;
      Pool rows(c, targets[c]);
      map<Support, Shape> byShape;
      for (auto &[edges, variants] : rows.variants) {
        Support support = 0;
        for (int i = 0; i < 21; ++i)
          if (edges & (Word(3) << (2 * i)))
            support |= 1u << i;
        bool triangleFree = !containsTriangle(support);
        if (!exceptions && triangleFree)
          continue;
        Phase p;
        p.edges = edges;
        for (const Row &r : variants) {
          auto win = list.wins(r);
          intersect(p.good, win);
          p.actual.push_back({r, win});
        }
        auto &shape = byShape[support];
        shape.edges = support;
        shape.triangleFree = triangleFree;
        intersect(shape.good, p.good);
        shape.phases.push_back(move(p));
      }
      if (!exceptions)
        assert(byShape.size() == ((targets[c] - 2) / 2 == c ? 10u : 20u));
      for (auto &entry : byShape)
        optionsByColor[c].push_back(move(entry.second));
    }
    stable_sort(order.begin(), order.end(), [&](int a, int b) {
      return optionsByColor[a].size() < optionsByColor[b].size();
    });
  }
  bool actual(const array<const Phase *, 7> &phases,
              array<const Row *, 7> &rows, int d, Scores good) {
    if (d == 7) {
      ++individual;
      if (common(good))
        return true;
      ++direct;
      Bad bad{};
      markClosed(fixedRow(), bad);
      for (auto r : rows) {
        markClosed(*r, bad);
        Row ref;
        transform(r->begin(), r->end(), ref.begin(), mirror);
        markClosed(ref, bad);
      }
      return works(bad, list.root);
    }
    Scores shared = good;
    for (int j = d; j < 7; ++j)
      intersect(shared, phases[j]->good);
    if (common(shared))
      return true;
    for (const auto &alt : phases[d]->actual) {
      rows[d] = &alt.r;
      auto val = good;
      intersect(val, alt.good);
      if (!actual(phases, rows, d + 1, val))
        return false;
    }
    return true;
  }
  // The exterior masks select one of the two ring-edge orbits on each
  // projected edge. Distinct pairs must use disjoint orbit masks.
  bool phase(array<const Phase *, 7> &pick, unsigned pending, Word used,
             Scores good) {
    if (!pending) {
      assert(__builtin_popcountll(used) == 42);
      ++leaves;
      if (common(good))
        return true;
      array<const Row *, 7> rows{};
      return actual(pick, rows, 0, ones());
    }
    Scores shared = good;
    unsigned selected = 7;
    size_t best = 10000;
    for (unsigned free = pending; free; free &= free - 1) {
      int i = first(free);
      size_t count = 0;
      for (const Phase &p : deck[i]->phases)
        if (!(p.edges & used)) {
          ++count;
          intersect(shared, p.good);
        }
      if (!count)
        return true;
      if (count < best) {
        best = count;
        selected = i;
      }
    }
    if (common(shared))
      return true;
    for (const auto &p : deck[selected]->phases)
      if (!(p.edges & used)) {
        pick[selected] = &p;
        auto val = good;
        intersect(val, p.good);
        if (!phase(pick, pending ^ (1u << selected), used | p.edges, val))
          return false;
      }
    return true;
  }
  bool verify(Scores good) {
    ++covers;
    if (common(good))
      return true;
    ++refined;
    array<const Phase *, 7> rows{};
    return phase(rows, 127, 0, ones());
  }
  // Each of the 21 unordered ring pairs must occur exactly twice across
  // the seven projected rows, once for each possible endpoint parity.
  bool walk(int d, Support used, Support twice, Scores good, int need) {
    constexpr Support all = (1u << 21) - 1;
    int c = order[d];
    if (need > 7 - d || (d == 6 && used != all))
      return true;
    for (auto &row : optionsByColor[c]) {
      if (int(row.triangleFree) > need ||
          (d == 6 && int(row.triangleFree) != need))
        continue;
      if (row.edges & twice || (d == 6 && (twice | (row.edges & used)) != all))
        continue;
      deck[c] = &row;
      auto val = good;
      intersect(val, row.good);
      bool ok = d == 6
                    ? verify(val)
                    : walk(d + 1, used | row.edges, twice | (row.edges & used),
                           val, need - int(row.triangleFree));
      if (!ok)
        return false;
    }
    return true;
  }
};
int main(int argc, char **argv) {
  if (argc != 5)
    return 2;
  ifstream f(argv[1]);
  int i, root, k;
  if (!number(argv[2], i) || !number(argv[3], root) || !number(argv[4], k) ||
      i >= 21 || root >= 16 || k > 7)
    return 2;
  array<int, 7> t{};
  for (int j = 0; j <= i; ++j) {
    int offset;
    if (!(f >> offset))
      return 2;
    for (int &x : t)
      if (!(f >> x))
        return 2;
  }
  Checker check(t, root, k);
  if (!check.walk(0, 0, 0, ones(), k))
    return 1;
  cout << "star " << i << ", root " << root << ", exceptions " << k
       << ", supports " << check.covers << ", refined " << check.refined
       << ", phase leaves " << check.leaves << ", tested variants "
       << check.individual << ", direct searches " << check.direct << endl;
}
