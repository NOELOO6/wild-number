#include "matching-orbits.hpp"

// Recheck just the first-level representatives congruent to 0 modulo 6 in
// the free Klein action. A child is determined by its next exact-cover bundle.
int main(int argc, char **argv) {
  int shard, stride;
  if (argc != 3 || !number(argv[1], shard) || !number(argv[2], stride) ||
      shard >= stride)
    return 2;
  Motion action("V00004");
  Catalogue cat(action);
  assert(cat.matchings == 2027025);
  Layouts layouts(cat, 0);
  Search search(cat, 0, layouts);
  Mask all = (Mask(1) << action.orbits) - 1;
  int anchor = search.pivot(all);
  Centralizer central(action, 0, anchor);
  auto heads = central.heads(cat, search.at[anchor]);
  Count covers = 0, palettes = 0, wholeCovers = 0, wholePalettes = 0;
  size_t total = 0, tested = 0;
  for (size_t k = 0; k < heads.size(); k += 6) {
    auto [firstId, weight] = heads[k];
    const auto &firstBundle = cat.bundles[firstId];
    int id = search.build(all ^ firstBundle.occupied);
    if (id == 0)
      continue;
    assert(id != 1);
    const auto &node = search.nodes[id];
    wholeCovers += weight * node.covers;
    wholePalettes += weight * firstBundle.variants.size() * node.models;
    for (auto [secondId, tail] : node.edges) {
      size_t serial = total++;
      if (int(serial % stride) != shard)
        continue;
      search.selected = {firstId, secondId};
      auto both =
          meet(layouts.byBundle[firstId].all, layouts.byBundle[secondId].all);
      if (!search.walk(tail, both))
        return 1;
      const auto &leaf = search.nodes[tail];
      covers += weight * leaf.covers;
      palettes += weight * firstBundle.variants.size() *
                  cat.bundles[secondId].variants.size() * leaf.models;
      ++tested;
    }
  }
  cout << "Free Klein shard " << shard << "/" << stride << ", children "
       << tested << "/" << total << ", weighted covers " << decimal(covers)
       << "/" << decimal(wholeCovers) << ", weighted palettes "
       << decimal(palettes) << "/" << decimal(wholePalettes) << endl;
}
