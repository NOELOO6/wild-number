// Enumerate small obstructions to partitioning nine labeled sockets into
// triples. See nine-point-blockers.md for the reduction to bounded vertex
// covers.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Bits = std::uint64_t;
using Graph = std::uint32_t;

constexpr Bits allTriples = (Bits{1} << 56) - 1;
void require(bool ok) {
  if (!ok)
    throw std::logic_error("census check failed");
}
int edge(int x, int y) {
  if (x > y)
    std::swap(x, y);
  return y * (y - 1) / 2 + x;
}
bool adjacent(Graph graph, int x, int y) {
  return x != y && ((graph >> edge(x, y)) & 1);
}

// Refine vertex classes by their neighbor counts and then try every ordering
// within each class. The number attaining the canonical form is |Aut(G)|.
std::pair<Graph, int> canonical(int n, Graph graph) {
  std::vector<int> colors(n), order(n);
  for (int step = 0; step < n; ++step) {
    std::vector<std::array<int, 9>> profiles(n);
    for (int x = 0; x < n; ++x) {
      profiles[x][0] = colors[x];
      for (int y = 0; y < n; ++y)
        if (adjacent(graph, x, y))
          ++profiles[x][1 + colors[y]];
    }
    auto sorted = profiles;
    std::sort(sorted.begin(), sorted.end());
    sorted.erase(std::unique(sorted.begin(), sorted.end()), sorted.end());
    auto previous = colors;
    for (int x = 0; x < n; ++x)
      colors[x] = std::lower_bound(sorted.begin(), sorted.end(), profiles[x]) -
                  sorted.begin();
    if (previous == colors)
      break;
  }
  std::iota(order.begin(), order.end(), 0);
  std::sort(order.begin(), order.end(), [&](int x, int y) {
    return std::pair(colors[x], x) < std::pair(colors[y], y);
  });
  Graph minimum = ~Graph{0};
  int attaining = 0;
  auto extend = [&](auto &&self, int first, Graph code) -> void {
    if (first == n) {
      if (code < minimum) {
        minimum = code;
        attaining = 0;
      }
      if (code == minimum)
        ++attaining;
      return;
    }
    int last = first + 1;
    while (last < n && colors[order[last]] == colors[order[first]])
      ++last;
    do {
      Graph next = code;
      for (int y = first; y < last; ++y)
        for (int x = 0; x < y; ++x)
          if (adjacent(graph, order[x], order[y]))
            next |= Graph{1} << edge(x, y);
      self(self, last, next);
    } while (
        std::next_permutation(order.begin() + first, order.begin() + last));
  };
  extend(extend, 0, 0);
  return {minimum, attaining};
}

std::set<Graph> eightPointGraphs() {
  constexpr int counts[] = {1, 1, 2, 4, 11, 34, 156, 1044, 12346};
  std::set<Graph> graphs{0};
  for (int n = 2; n <= 8; ++n) {
    std::set<Graph> next;
    for (Graph graph : graphs)
      for (int row = 0; row < (1 << (n - 1)); ++row)
        next.insert(canonical(n, graph | (Graph(row) << edge(0, n - 1))).first);
    require(int(next.size()) == counts[n]);
    graphs.swap(next);
  }
  return graphs;
}

// Maximum number of disjoint opposite pairs for one possible root mate,
// subject to the three-edge limit from coarse connectivity.
int matching(const std::array<unsigned, 9> &neighbors, unsigned vertices,
             int limit) {
  if (!limit || std::popcount(vertices) < 2)
    return 0;
  int x = std::countr_zero(vertices);
  unsigned rest = vertices & (vertices - 1);
  int best = 0;
  for (unsigned choices = neighbors[x] & rest; choices;
       choices &= choices - 1) {
    unsigned bit = choices & -choices;
    best = std::max(best, 1 + matching(neighbors, rest ^ bit, limit - 1));
    if (best == limit)
      return best;
  }
  return std::max(best, matching(neighbors, rest, limit));
}

// Necessary conditions on a blocking family in a coarsely connected frame.
// Each selected rooted triple has one chosen root mate. Its opposite pair
// consumes an edge of that color and the same pair cannot be used elsewhere.
struct RootChoice {
  int deficit;
  Bits pairs, triples, complement;
  unsigned vertices;
};

struct LinkedRoots {
  int slack;
  std::array<std::vector<RootChoice>, 9> choices;
  long long nodes = 0;
  std::array<unsigned, 9> occupied{};
  // Each bit indexes a triple outside the candidate cover.
  std::array<Bits, 512> outside{};
  std::vector<unsigned> outsideTriples;
  LinkedRoots(const std::vector<unsigned> &bad, int budget)
      : slack(27 + budget - int(bad.size())) {
    std::array<Bits, 512> inside{};
    for (size_t i = 0; i < bad.size(); ++i)
      inside[bad[i]] = Bits{1} << i;
    int index = 0;
    for (unsigned t = 0; t < 512; ++t)
      if (std::popcount(t) == 3 && !inside[t]) {
        outside[t] = Bits{1} << index++;
        outsideTriples.push_back(t);
      }
    require(bad.size() < 64 && index < 64);
    for (int c = 0; c < 9; ++c) {
      auto extend = [&](auto &&self, size_t at, int count, unsigned occupied,
                        Bits edges, Bits triples) -> void {
        if (3 - count <= slack) {
          Bits comp = count == 3 ? outside[511 ^ occupied] : 0;
          if (!comp || slack > 0)
            choices[c].push_back({3 - count, edges, triples, comp, occupied});
        }
        if (count == 3)
          return;
        for (size_t i = at; i < bad.size(); ++i)
          if (bad[i] & (1u << c)) {
            unsigned pair = bad[i] ^ (1u << c);
            if (pair & occupied)
              continue;
            int e = edge(std::countr_zero(pair),
                         std::countr_zero(pair & (pair - 1)));
            self(self, i + 1, count + 1, occupied | pair,
                 edges | (Bits{1} << e), triples | inside[bad[i]]);
          }
      };
      extend(extend, 0, 0, 0, 0, 0);
    }
  }

  // A forced complementary triple can itself be rooted. To use that
  // possibility the appropriate color must actually have a free edge.
  bool finish(Bits edges, Bits pending, Bits handled, int remaining) {
    if (!pending)
      return true;
    int offset = std::countr_zero(pending);
    Bits bit = Bits{1} << offset;
    pending ^= bit;
    handled |= bit;
    unsigned triple = outsideTriples[offset];
    for (unsigned choices = triple; choices; choices &= choices - 1) {
      int c = std::countr_zero(choices);
      unsigned opposite = triple ^ (1u << c);
      int e = edge(std::countr_zero(opposite),
                   std::countr_zero(opposite & (opposite - 1)));
      if ((edges & (Bits{1} << e)) || (occupied[c] & opposite) ||
          std::popcount(occupied[c]) == 6)
        continue;
      occupied[c] ^= opposite;
      Bits added =
          std::popcount(occupied[c]) == 6 ? outside[511u ^ occupied[c]] : 0;
      Bits next = pending | (added & ~handled);
      if (finish(edges | (Bits{1} << e), next, handled, remaining))
        return true;
      occupied[c] ^= opposite;
    }
    return remaining > 0 && finish(edges, pending, handled, remaining - 1);
  }

  bool possible(unsigned colors, Bits edges, Bits triples, Bits forced,
                int remaining) {
    ++nodes;
    if (!colors)
      return finish(edges, forced, 0, remaining);
    // Count each remaining color’s minimum number of empty slots; then branch
    // on the color with the fewest compatible rows.
    std::array<int, 9> minimum{};
    int total = 0;
    Bits availableTriples = 0;
    auto allowed = [&](const RootChoice &option) {
      return option.deficit <= remaining && !(edges & option.pairs) &&
             !(triples & option.triples) &&
             std::popcount(forced | option.complement) <= slack;
    };
    for (unsigned active = colors; active; active &= active - 1) {
      int c = std::countr_zero(active), d = 4;
      for (const auto &option : choices[c])
        if (allowed(option)) {
          d = std::min(d, option.deficit);
          availableTriples |= option.triples;
        }
      if (d == 4)
        return false;
      minimum[c] = d;
      total += d;
    }
    if (total > remaining ||
        std::popcount(availableTriples) < 3 * std::popcount(colors) - remaining)
      return false;
    int chosen = -1, fewest = 10000;
    for (unsigned active = colors; active; active &= active - 1) {
      int c = std::countr_zero(active), count = 0;
      for (const auto &option : choices[c])
        if (option.deficit <= remaining - total + minimum[c] && allowed(option))
          ++count;
      if (count < fewest) {
        chosen = c;
        fewest = count;
      }
    }
    for (const auto &option : choices[chosen]) {
      if (option.deficit > remaining - total + minimum[chosen] ||
          !allowed(option))
        continue;
      occupied[chosen] = option.vertices;
      if (possible(colors ^ (1u << chosen), edges | option.pairs,
                   triples | option.triples, forced | option.complement,
                   remaining - option.deficit))
        return true;
    }
    return false;
  }
  bool possible() { return possible(511, 0, 0, 0, slack); }
};

struct Pivot {
  Graph graph;
  int degree;
  std::array<unsigned, 56> triples{};
  std::array<Bits, 56> neighbors{};
  std::array<Bits, 8> through{};
  std::array<int, 8> capacity{};
  int limit;
  long long nodes = 0;
  int majorityLeaves = 0;
  bool withRoots, actual, listMinimal;
  int budget;
  long long orientationNodes = 0, orientationLeaves = 0;

  Pivot(Graph graph, int degree, bool withRoots, bool actual, int budget,
        bool listMinimal = false)
      : graph(graph), degree(degree),
        limit(std::min(listMinimal ? budget : (withRoots ? 27 + budget : 34),
                       3 * degree) -
              degree),
        withRoots(withRoots), actual(actual), listMinimal(listMinimal),
        budget(budget) {
    int index = 0;
    for (unsigned s = 0; s < 256; ++s)
      if (std::popcount(s) == 3)
        triples[index++] = s;
    for (int x = 0; x < 8; ++x) {
      int good = 0;
      for (int y = 0; y < 8; ++y)
        good += adjacent(graph, x, y);
      capacity[x] = degree - (7 - good);
      for (int i = 0; i < 56; ++i)
        if (triples[i] & (1u << x))
          through[x] |= Bits{1} << i;
    }
    for (int i = 0; i < 56; ++i)
      for (int j = 0; j < i; ++j) {
        if (triples[i] & triples[j])
          continue;
        unsigned pair = 255u ^ (triples[i] | triples[j]);
        if (adjacent(graph, std::countr_zero(pair),
                     std::countr_zero(pair & (pair - 1)))) {
          neighbors[i] |= Bits{1} << j;
          neighbors[j] |= Bits{1} << i;
        }
      }
  }

  void checkLeaf(Bits picked) {
    std::vector<unsigned> bad;
    for (int y = 0; y < 8; ++y)
      for (int x = 0; x < y; ++x)
        if (!adjacent(graph, x, y))
          bad.push_back(256u | (1u << x) | (1u << y));
    for (int i = 0; i < 56; ++i)
      if ((picked >> i) & 1)
        bad.push_back(triples[i]);

    if (listMinimal) {
      // For minimality each triple must be the unique bad block of a partition.
      std::array<bool, 512> present{};
      for (unsigned t : bad)
        present[t] = true;
      for (unsigned t : bad) {
        unsigned rest = 511u ^ t;
        bool essential = false;
        for (unsigned a = rest; a; a = (a - 1) & rest)
          if (std::popcount(a) == 3 && !present[a] && !present[rest ^ a]) {
            essential = true;
            break;
          }
        if (!essential)
          return;
      }
      std::cout << bad.size() << ' ' << graph << ' ' << picked << '\n';
      return;
    }
    if (!withRoots) {
      // The only non-star terminal family has exactly 34 bad triples.
      // A strict superset cannot fit in the current budget.
      require(bad.size() == 34);
      unsigned special = 256;
      for (int x = 0; x < 8; ++x) {
        bool isolated = true;
        for (int y = 0; y < 8; ++y)
          if (adjacent(graph, x, y))
            isolated = false;
        if (isolated)
          special |= 1u << x;
      }
      require(std::popcount(special) == 4);
      for (unsigned triple : bad)
        require(std::popcount(triple & special) >= 2);
      ++majorityLeaves;
      return;
    }
    for (unsigned s = 0; s < 512; ++s) {
      int size = std::popcount(s), inside = 0, majority = 0;
      std::array<int, 9> degrees{};
      for (unsigned triple : bad) {
        int overlap = std::popcount(triple & s);
        if (overlap >= 2)
          ++majority;
        if (overlap == 3) {
          ++inside;
          for (int x = 0; x < 9; ++x)
            degrees[x] += (triple >> x) & 1;
        }
      }
      // In seven points, at least r−14 rows must use three pairs to
      // account for r rooted triples. They force distinct complementary
      // triples on the same exterior pair, of which at most three are rooted.
      if (actual && size == 7 && inside > budget + 17)
        return;
      int slots = size ? std::min(3, (size - 1) / 2) : 0;
      if (inside > size * slots + budget ||
          majority > 3 * size * (size - 1) / 2 + budget)
        return;
      int excess = 0;
      for (int x = 0; x < 9; ++x)
        if (s & (1u << x))
          excess += std::max(0, degrees[x] - (slots + size - 1));
      if (excess > 3 * budget)
        return;
    }
    // In the remaining leaves, use the individual matching capacities of
    // the nine root colors on a restricted subfamily of bad triples.
    for (unsigned s = 0; s < 512; ++s)
      for (int threshold = 1; threshold <= 3; ++threshold) {
        std::array<std::array<unsigned, 9>, 9> pairs{};
        int count = 0;
        for (unsigned triple : bad)
          if (std::popcount(triple & s) >= threshold) {
            ++count;
            for (unsigned points = triple; points; points &= points - 1) {
              int x = std::countr_zero(points);
              unsigned opposite = triple ^ (1u << x);
              int a = std::countr_zero(opposite),
                  b = std::countr_zero(opposite & (opposite - 1));
              pairs[x][a] |= 1u << b;
              pairs[x][b] |= 1u << a;
            }
          }
        if (count <= budget)
          continue;
        int rooted = 0;
        for (int x = 0; x < 9; ++x)
          rooted += matching(pairs[x], 511u ^ (1u << x), 3);
        if (count > rooted + budget)
          return;
      }
    if (actual) {
      LinkedRoots orientations(bad, budget);
      ++orientationLeaves;
      bool yes = orientations.possible();
      orientationNodes += orientations.nodes;
      if (!yes)
        return;
      std::cerr << "surviving leaf " << graph << " " << picked << " degree "
                << degree << " size " << bad.size() << std::endl;
    }
    throw std::runtime_error(
        "cover remains compatible with the tested conditions");
  }

  void search(Bits picked, Bits available) {
    ++nodes;
    int left = limit - std::popcount(picked);
    if (left < 0)
      return;
    Bits mandatory = 0;
    for (int x = 0; x < 8; ++x) {
      int count = std::popcount(picked & through[x]);
      if (count > capacity[x])
        return;
      if (count == capacity[x]) {
        for (Bits excluded = available & through[x]; excluded;
             excluded &= excluded - 1)
          mandatory |= neighbors[std::countr_zero(excluded)] & available;
      }
    }
    if (mandatory) {
      search(picked | mandatory, available ^ mandatory);
      return;
    }
    int vertex = -1, maxDegree = 0;
    for (Bits free = available; free; free &= free - 1) {
      int v = std::countr_zero(free);
      int d = std::popcount(neighbors[v] & available);
      if (d > maxDegree) {
        vertex = v;
        maxDegree = d;
      }
    }
    if (!maxDegree) {
      checkLeaf(picked);
      return;
    }
    int matched = 0;
    for (Bits free = available; free;) {
      int v = std::countr_zero(free);
      free &= free - 1;
      Bits partners = free & neighbors[v];
      if (partners) {
        free ^= partners & -partners;
        if (++matched > left)
          return;
      }
    }
    Bits bit = Bits{1} << vertex, others = neighbors[vertex] & available;
    search(picked | bit, available ^ bit);
    if (maxDegree <= left)
      search(picked | others, available ^ (bit | others));
  }
};
} // namespace

int main(int argc, char **argv) try {
  if (argc == 2 && std::string(argv[1]) == "--minimal-covers") {
    for (Graph graph : eightPointGraphs()) {
      int degree = 28 - std::popcount(graph);
      if (degree < 10)
        continue;
      Pivot pivot(graph, degree, false, false, 42, true);
      pivot.search(0, allTriples);
    }
    return 0;
  }
  // An optional budget explores a stronger bound using physical matching cuts.
  if (argc > 2)
    throw std::invalid_argument("expected at most one exterior budget");
  int requested = argc == 2 ? std::stoi(argv[1]) : 14;
  if (requested < 12 || requested > 16)
    throw std::invalid_argument("budget must be 12 through 16");
  auto graphs = eightPointGraphs();
  long long labeled = 0;
  for (Graph graph : graphs) {
    int aut = canonical(8, graph).second;
    require(40320 % aut == 0);
    labeled += 40320 / aut;
  }
  require(labeled == (1 << 28));
  std::cout << graphs.size() << " isomorphism types, " << labeled
            << " labeled pivot graphs\n";
  for (int mode = argc == 2 ? 2 : 0; mode < 3; ++mode) {
    bool rooted = mode != 0, actual = mode == 2;
    int budget = actual ? requested : 12;
    int inspected = 0, majorities = 0;
    long long nodes = 0, orientationNodes = 0, orientationLeaves = 0;
    for (Graph graph : graphs) {
      int degree = 28 - std::popcount(graph);
      if (degree < 10 || degree > (rooted ? 11 + budget : 27))
        continue;
      Pivot pivot(graph, degree, rooted, actual, budget);
      pivot.search(0, allTriples);
      nodes += pivot.nodes;
      majorities += pivot.majorityLeaves;
      orientationNodes += pivot.orientationNodes;
      orientationLeaves += pivot.orientationLeaves;
      ++inspected;
    }
    require(majorities == (rooted ? 0 : 1));
    std::cout << (actual   ? "Actual exterior triples, budget " +
                                 std::to_string(budget)
                  : rooted ? "Twelve arbitrary extra triples"
                           : "Non-star blockers through size 34")
              << ": " << inspected << " pivot types, " << nodes
              << " search nodes, " << majorities
              << " four-point majority leaves, " << orientationLeaves
              << " orientation leaves, " << orientationNodes
              << " orientation nodes" << std::endl;
  }
} catch (const std::exception &failure) {
  std::cerr << failure.what() << std::endl;
  return 1;
}
