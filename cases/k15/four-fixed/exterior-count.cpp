#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using Word = uint32_t;
using Partition = array<Word, 6>;
struct Expo {
  unsigned x, y, phase;
};
struct Bundle {
  Word mask;
};
struct Exterior {
  vector<Expo> edges;
  array<array<vector<Bundle>, 24>, 2> pivot;
  unordered_map<Word, int> type;
  Exterior(const array<unsigned, 18> &rows) {
    unsigned available[6][6] = {};
    for (auto e : rows) {
      auto u = __builtin_ctz(e) - 4, v = __builtin_ctz(e & (e - 1)) - 4;
      auto a = u / 2, b = v / 2;
      if (a != b) {
        auto bit = 1u << ((u ^ v) & 1);
        available[a][b] |= bit;
        available[b][a] |= bit;
      }
    }
    for (unsigned a = 0; a < 6; ++a)
      for (unsigned b = a + 1; b < 6; ++b)
        for (unsigned p = 0; p < 2; ++p)
          if (!(available[a][b] & (1u << p)))
            edges.push_back({a, b, p});
    assert(edges.size() == 24);
    for (int d = 3; d < 24; ++d)
      for (int c = 2; c < d; ++c)
        for (int b = 1; b < c; ++b)
          for (int a = 0; a < b; ++a) {
            Word m = (1u << a) | (1u << b) | (1u << c) | (1u << d);
            // A starter selects one endpoint of each orbit edge. At any ring
            // it must use distinct positions, and it cannot use both phases
            // of a ring pair (their endpoints would not fit in one matching).
            unsigned ends[4] = {};
            bool ok = true;
            array<int, 6> degree{};
            int k = 0;
            for (auto ix : {a, b, c, d}) {
              auto e = edges[ix];
              auto loc = (1u << e.x) | (1u << e.y);
              if (find(ends, ends + k, loc) != ends + k) {
                ok = false;
                break;
              }
              ends[k++] = loc;
              if (++degree[e.x] > 2 || ++degree[e.y] > 2) {
                ok = false;
                break;
              }
            }
            if (!ok)
              continue;
            bool realizable = false;
            for (unsigned signs = 0; signs < 16 && !realizable; ++signs) {
              unsigned used = 0;
              int j = 0;
              for (auto ix : {a, b, c, d}) {
                auto e = edges[ix];
                auto s = (signs >> j++) & 1;
                used |=
                    (1u << (2 * e.x + s)) | (1u << (2 * e.y + (s ^ e.phase)));
              }
              realizable = __builtin_popcount(used) == 8;
            }
            if (!realizable)
              continue;
            int kind = count(degree.begin(), degree.end(), 1) /
                       2; // 0,1,2 for two, three, four rings
            type.emplace(m, kind);
            for (auto ix : {a, b, c, d})
              pivot[kind != 0][ix].push_back({m});
          }
  }
};
struct Counter {
  const Exterior &ex;
  unordered_map<Word, array<uint64_t, 7>> cache;
  array<uint64_t, 7> count(Word free) {
    if (!free)
      return {1};
    if (__builtin_popcount(free) == 4) {
      array<uint64_t, 7> z{};
      auto it = ex.type.find(free);
      if (it != ex.type.end())
        z[it->second != 0] = 1;
      return z;
    }
    auto found = cache.find(free);
    if (found != cache.end())
      return found->second;
    array<uint64_t, 7> out{};
    int p = __builtin_ctz(free);
    for (int k = 0; k <= 1; ++k)
      for (auto b : ex.pivot[k][p]) {
        if ((free & b.mask) != b.mask)
          continue;
        auto next = count(free ^ b.mask);
        for (int t = 0; t + k <= 6; ++t)
          out[t + k] += next[t];
      }
    return cache.emplace(free, out).first->second;
  }
};
int main(int argc, char **argv) {
  if (argc != 3 && argc != 4)
    return 2;
  ifstream f(argv[1]);
  array<unsigned, 18> fixed;
  for (int i = 0; i <= stoi(argv[2]); ++i)
    for (auto &e : fixed)
      if (!(f >> e))
        return 2;
  Exterior ex(fixed);
  Counter c{ex, {}};
  if (argc == 4) {
    ifstream masks(argv[3]);
    if (!masks) return 2;
    unordered_map<Word,bool> used;
    uint64_t covers = 0;
    Word mask;
    while (masks >> mask) {
      if (!ex.type.count(mask) || ex.type.at(mask) != 0 ||
          !used.emplace(mask, true).second) return 2;
      covers += c.count(0xffffffu ^ mask)[5];
    }
    if (!masks.eof()) return 2;
    cout << "regular masks " << used.size() << ", shard covers " << covers << endl;
    return 0;
  }
  auto cnt = c.count(0xffffffu);
  cout << "masks " << ex.type.size() << ", partial-union states "
       << c.cache.size() << ", covers by exceptions";
  for (auto v : cnt)
    cout << " " << v;
  cout << endl;
}
