#include "forest_bounds.hpp"

// Upper-bound the probability that a partition of a q-point cell avoids every
// one- and two-triple obstruction, for m in the specified K51 interval.
int main(int argc, char **argv) {
  if (argc != 3) return 1;
  int lo = stoi(argv[1]), hi = stoi(argv[2]);
  if (lo < 425 || lo > hi || hi > 1275) throw logic_error("invalid rooted-triple interval");
  const Int w = 1275, d = 7*w + min(w, 3*(w-lo)/2), h = 114*hi - 22*w;
  Model model(51, {lo, hi}, {0, d}, {0, 10*d+h}, {0, h}, 64, readTables(51), census(51));
  for (int q = 0; q <= 51; q += 3) {
    Int bound = q ? model.disjointSum(q, 0, 0).p.hi : unit;
    if (q >= 12) {
      // At order two the exceptional pair of marked edges shares a triple.
      const auto &region = model.reg[q];
      Int wedges = model.maxW(q, region.v.lo, region.b);
      Int wedgeMass = model.normalized({0, wedges}, q, 3).hi;
      auto remainder = model.disjointSum(q-9, 0, 0).p;
      auto overlap = prod({0, ceilDiv(wedgeMass, 2)}, remainder);
      bound = min(bound, model.disjointSum(q, 2, 0).p.hi + overlap.hi);
    }
    cout << q << ' ' << ceilDiv(bound, unit/100000000) << '\n';
  }
}
