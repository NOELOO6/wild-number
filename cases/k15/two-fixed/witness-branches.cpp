#include "two-stars.hpp"
#include <set>
struct Pick {
  Word used;
  Row row;
  Scores good;
};
using Options = array<vector<int>, 7>;
struct StarSearch {
  array<vector<Pick>, 7> pools;
  Options initial;
  int root;
  uint64_t nodes = 0, limit = 0;
  static constexpr Word all = (Word(1) << 42) - 1;
  StarSearch(const array<int, 7> &t, int r) : root(r) {
    Witnesses w(r);
    for (int c = 0; c < 7; ++c) {
      Pool pool(c, t[c]);
      for (const auto &[u, vs] : pool.variants)
        for (const auto &v : vs)
          pools[c].push_back({u, v, w.wins(v)});
      initial[c].resize(pools[c].size());
      iota(initial[c].begin(), initial[c].end(), 0);
    }
  }
  bool run(const Options &opts, unsigned cols, Word used, Scores possible,
           array<int, 7> saved) {
    if (++nodes > limit)
      throw runtime_error("node budget exceeded before verification finished");

    if (!cols) {
      assert(used == all);
      if (common(possible)) {
        return true;
      }
      Bad b{};
      markClosed(fixedRow(), b);
      for (int c = 0; c < 7; ++c) {
        auto r = pools[c][saved[c]].row;
        markClosed(r, b);
        transform(r.begin(), r.end(), r.begin(), mirror);
        markClosed(r, b);
      }
      return works(b, root);
    }
    Options live;
    array<Word, 7> covers{};
    Scores sure = possible;
    for (int c = 0; c < 7; ++c)
      if (cols >> c & 1) {
        for (int i : opts[c]) {
          auto &p = pools[c][i];
          if (p.used & used)
            continue;
          live[c].push_back(i);
          covers[c] |= p.used;
        }
        if (live[c].empty()) {
          return true;
        }
      }
    Word potential = used;
    for (auto m : covers)
      potential |= m;
    if (potential != all) {
      return true;
    }
    for (int c = 0; c < 7; ++c)
      if (cols >> c & 1) {
        Word others = used;
        for (int k = 0; k < 7; ++k)
          if (k != c)
            others |= covers[k];
        auto missing = all ^ others;
        auto &vs = live[c];
        if (missing)
          vs.erase(remove_if(vs.begin(), vs.end(),
                             [&](int i) {
                               return bool(missing & ~pools[c][i].used);
                             }),
                   vs.end());
        if (vs.empty()) {
          return true;
        }
        if (common(sure))
          for (int i : vs) {
            sure = meet(sure, pools[c][i].good);
            if (!common(sure))
              break;
          }
      }
    if (common(sure)) {
      return true;
    }
    // The exact small-side cuts of all surviving rows sometimes admit a
    // partition outside the seed bank. If so it works for every completion in
    // the node. The masks of three remaining rows must partition the eighteen
    // unused exterior orbits. Two rows determine the exact mask of the third.
    if (__builtin_popcount(cols) == 3) {
      array<int, 3> order{};
      int j = 0;
      for (int c = 0; c < 7; ++c)
        if (cols >> c & 1)
          order[j++] = c;
      sort(order.begin(), order.end(),
           [&](int a, int b) { return live[a].size() < live[b].size(); });
      int a = order[0], b = order[1], c = order[2];
      unordered_map<Word, vector<int>> finish;
      for (int k : live[c])
        finish[pools[c][k].used].push_back(k);
      for (int i : live[a]) {
        auto &x = pools[a][i];
        for (int j : live[b]) {
          auto &y = pools[b][j];
          if (x.used & y.used)
            continue;
          auto found = finish.find(all ^ (used | x.used | y.used));
          if (found == finish.end())
            continue;
          auto xy = meet(possible, meet(x.good, y.good));
          for (int k : found->second)
            if (!common(meet(xy, pools[c][k].good))) {
              saved[a] = i;
              saved[b] = j;
              saved[c] = k;
              if (!run(live, 0, all, {}, saved))
                return false;
            }
        }
      }
      return true;
    }
    unsigned total = 0;
    for (auto &v : live)
      total += v.size();
    if (total <= 80) {
      Bad b{};
      markClosed(fixedRow(), b);
      auto add = [&](Row r) {
        markClosed(r, b);
        transform(r.begin(), r.end(), r.begin(), mirror);
        markClosed(r, b);
      };
      for (int c = 0; c < 7; ++c)
        if (cols >> c & 1) {
          for (int i : live[c])
            add(pools[c][i].row);
        } else
          add(pools[c][saved[c]].row);
      if (works(b, root)) {
        return true;
      }
    }
    vector<unsigned> choices;
    for (int w = 0; w < windows; ++w) {
      Bits z = possible[w];
      while (z) {
        uint64_t lo = z;
        int i =
            lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll(uint64_t(z >> 64));
        choices.push_back(w * 128 + i);
        z &= z - 1;
      }
    }
    int chosen = -1, c0 = -1;
    unsigned best = ~0u;
    for (int c = 0; c < 7; ++c)
      if ((cols >> c & 1) && live[c].size() < best) {
        best = live[c].size();
        c0 = c;
      }
    for (unsigned j = 0; j < min<unsigned>(40, choices.size()); ++j) {
      unsigned bit =
          choices[j * choices.size() / min<unsigned>(40, choices.size())];
      unsigned count = 0;
      for (int c = 0; c < 7 && count < best; ++c)
        if (cols >> c & 1)
          for (int i : live[c]) {
            count += !(pools[c][i].good[bit / 128] >> (bit % 128) & 1);
            if (count >= best)
              break;
          }
      if (!count) {
        return true;
      }
      if (count < best) {
        best = count;
        chosen = bit;
      }
    }
    // A counterexample must defeat the chosen layout in some remaining color.
    // Assign it to the first offending color. Earlier colors retain only their
    // safe rows in subsequent branches. Without a seed layout, enumerate a
    // color.
    for (int c = 0; c < 7; ++c)
      if ((cols >> c & 1) && (chosen >= 0 || c == c0)) {
        vector<int> safe;
        for (int i : live[c]) {
          auto &p = pools[c][i];
          if (chosen >= 0 && (p.good[chosen / 128] >> (chosen % 128) & 1)) {
            safe.push_back(i);
            continue;
          }
          saved[c] = i;
          if (!run(live, cols ^ (1u << c), used | p.used,
                   meet(possible, p.good), saved))
            return false;
        }
        if (chosen >= 0) {
          live[c] = move(safe);
          if (live[c].empty())
            break;
        }
      }
    return true;
  }
};

// The axes may be exchanged when the marked vertex is fixed. In that case
// the signed star permutation is conjugated to its inverse and the endpoint
// previously incident to axis 1 determines how to normalize a matching.
using Perm = array<int, 16>;
Word rowCode(const Row &r) {
  Word w = 0;
  for (auto e : r) {
    int a = first(e), b = first(e & (e - 1));
    w |= (Word(a) << (4 * b)) | (Word(b) << (4 * a));
  }
  return w;
}
vector<pair<int, int>> canonical(const array<int, 7> &target, int root, int c,
                                 const vector<Pick> &options, bool exchangeAxes) {
  Perm star{};
  for (int x = 0; x < 2; ++x)
    star[x] = x;
  for (int i = 0; i < 7; ++i) {
    star[2 + 2 * i] = target[i];
    star[3 + 2 * i] = target[i] ^ 1;
  }
  Perm inverse{};
  for (int v = 0; v < 16; ++v)
    inverse[star[v]] = v;
  array<int, 7> ring{0, 1, 2, 3, 4, 5, 6};
  vector<Perm> group;
  do {
    for (int swap = 0; swap <= int(exchangeAxes); ++swap) {
      int anchor = swap ? star[2 + 2 * c] : 2 + 2 * c;
      if (ring[(anchor - 2) / 2] != c || (swap && root < 2))
        continue;
      const Perm &relation = swap ? inverse : star;
      for (int bits = 0; bits < 128; ++bits) {
        Perm g{};
        g[0] = swap;
        g[1] = 1 ^ swap;
        for (int i = 0; i < 7; ++i) {
          g[2 + 2 * i] = 2 + 2 * ring[i] + (bits >> i & 1);
          g[3 + 2 * i] = g[2 + 2 * i] ^ 1;
        }
        if (g[root] != root)
          continue;
        bool ok = true;
        for (int v = 2; v < 16; ++v)
          if (g[star[v]] != relation[g[v]]) {
            ok = false;
            break;
          }
        if (ok)
          group.push_back(g);
      }
    }
  } while (next_permutation(ring.begin(), ring.end()));
  map<Word, int> byKey;
  for (int i = 0; i < int(options.size()); ++i)
    byKey.emplace(rowCode(options[i].row), i);
  assert(byKey.size() == options.size());
  vector<bool> seen(options.size());
  vector<pair<int, int>> reps;
  for (auto [key, i] : byKey) {
    if (seen[i])
      continue;
    set<int> orbit;
    for (auto &g : group) {
      Row image;
      int n = 0;
      for (auto e : options[i].row) {
        unsigned z = edge(g[first(e)], g[first(e & (e - 1))]);
        int anchor = g[0] ? star[2 + 2 * c] : 2 + 2 * c;
        image[n++] = g[anchor] & 1 ? mirror(z) : z;
      }
      orbit.insert(byKey.at(rowCode(image)));
    }
    for (int v : orbit) {
      assert(!seen[v]);
      seen[v] = true;
    }
    reps.emplace_back(i, orbit.size());
  }
  assert(count(seen.begin(), seen.end(), true) == int(options.size()));
  return reps;
}
int main(int argc, char **argv) {
  bool exchangeAxes = argc == 9 && string(argv[8]) == "--exchange-axes";
  if (argc != 8 && !exchangeAxes)
    return 2;
  ifstream f(argv[1]);
  int frame, root, color, firstRep, stride;
  uint64_t budget;
  if (!number(argv[2], frame) || frame >= 21 || !number(argv[3], root) ||
      root >= 16 || !number(argv[4], color) || color >= 7 ||
      !number(argv[5], firstRep) || !number(argv[6], stride) || !stride)
    return 2;
  budget = stoull(argv[7]);
  int skip;
  array<int, 7> target;
  for (int j = 0; j <= frame; ++j) {
    if (!(f >> skip))
      return 2;
    for (int &v : target)
      if (!(f >> v))
        return 2;
  }
  StarSearch s(target, root);
  s.limit = budget;
  auto reps = canonical(target, root, color, s.pools[color], exchangeAxes);
  assert(s.pools[color].size() ==
         ((target[color] - 2) / 2 == color ? 4480u : 5344u));
  if (firstRep >= int(reps.size()))
    return 2;
  cout << "Frame " << frame << ", root " << root << ", first color " << color
       << ", representatives " << reps.size() << ", actual rows "
       << s.pools[color].size() << endl;
  unsigned covered = 0;
  for (unsigned j = firstRep; j < reps.size(); j += stride) {
    auto [id, weight] = reps[j];
    auto &p = s.pools[color][id];
    array<int, 7> picked{};
    picked[color] = id;
    if (!s.run(s.initial, 127 ^ (1u << color), p.used, p.good, picked))
      return 1;
    covered += weight;
    cout << "Checked representative " << j << " with orbit size " << weight
         << endl;
  }
  cout << "Completed shard " << firstRep << "/" << stride << ", covered rows "
       << covered << ", search nodes " << s.nodes << endl;
  return 0;
}
