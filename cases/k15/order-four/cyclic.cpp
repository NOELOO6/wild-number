#include "matching-orbits.hpp"

int main(int argc, char **argv) {
  if (argc < 3 || argc > 5)
    return 2;
  Motion g(argv[1]);
  if (argc == 3 && string(argv[2]) == "count") {
    Catalogue cat(g);
    assert(cat.matchings == 2027025);
    CoverCount count(cat);
    auto [covers, models] = count.count((Mask(1) << g.orbits) - 1);
    cout << "independent type " << argv[1] << ", weighted covers "
         << decimal(covers) << ", weighted palettes " << decimal(models)
         << endl;
    return 0;
  }
  int root, shard = 0, stride = 1;
  if (!number(argv[2], root) ||
      find(g.roots.begin(), g.roots.end(), root) == g.roots.end() ||
      (argc >= 4 && !number(argv[3], shard)) ||
      (argc >= 5 && !number(argv[4], stride)) || shard >= stride)
    return 2;
  Catalogue c(g);
  assert(c.matchings == 2027025);
  Layouts w(c, root);
  Search s(c, root, w);
  Mask all = (Mask(1) << g.orbits) - 1;
  int anchor = s.pivot(all);
  Centralizer group(g, root, anchor);
  auto reps = group.heads(c, s.at[anchor]);
  cout << "type " << argv[1] << ", root " << root << ", edge orbits "
       << g.orbits << ", anchor " << anchor << ", heads " << s.at[anchor].size()
       << ", symmetries " << group.maps.size() << ", representatives "
       << reps.size() << endl;
  Count covers = 0, models = 0;
  int done = 0;
  for (int k = shard; k < int(reps.size()); k += stride) {
    auto [i, weight] = reps[k];
    auto &b = c.bundles[i];
    int j = s.build(all ^ b.occupied);
    s.selected = {i};
    if (!s.walk(j, w.byBundle[i].all)) {
      cerr << "Unresolved palette at representative " << k << endl;
      return 1;
    }
    covers += weight * s.nodes[j].covers;
    models += weight * b.variants.size() * s.nodes[j].models;
    ++done;
  }
  cout << "checked type " << argv[1] << ", root " << root << ", shard " << shard
       << "/" << stride << ", representatives " << done << ", weighted covers "
       << decimal(covers) << ", weighted palettes " << decimal(models)
       << ", covers split " << s.splits << ", direct searches " << s.direct
       << endl;
}
