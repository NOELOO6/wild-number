#pragma once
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
