#pragma once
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
