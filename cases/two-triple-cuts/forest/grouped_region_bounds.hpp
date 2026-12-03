// Rooted-label and six-set bounds for a region of q ordinary points.
#include <deque>

struct GroupedRegion {
  Region bounds;
  vector<Range> subdivisionsByCount;
};

// Balance degrees for the minimum, then fill at the upper endpoint for the
// maximum.
Range groupedCubic(Int count, Int total, Int lo, Int hi) {
  if (!count) {
    if (total)
      throw logic_error("empty class");
    return {0, 0};
  }
  if (total < count * lo || total > count * hi)
    throw logic_error("invalid degree class");
  Int a = total / count, rem = total % count, wd = hi - lo,
      extra = total - count * lo;
  Int top = count * choose3(lo);
  if (wd) {
    top += (extra / wd) * (choose3(hi) - choose3(lo));
    top += choose3(lo + extra % wd) - choose3(lo);
  }
  return {(count - rem) * choose3(a) + rem * choose3(a + 1), top};
}

#ifdef WILD_NUMBER_SIX_FACETS
// For any subfamily of closed six-sets, project the incidence inequalities
// in SixSetFacets.lean onto H and D. Every lower plane for X increases in D.
Int subdivisionLoss(Int h, Int d) {
  return max({10*d + ceilDiv(h,8), ceilDiv(7*h+374*d,38),
              ceilDiv(5*h+116*d,14), ceilDiv(h+12*d,2)});
}
#endif

GroupedRegion groupedRegion(int n, int q, Range m, Range d, Range x, Range f) {
  const Int k = n / 2, w = choose2(n), L = n * choose3(k);
  const Int z = n - q, edges = choose2(q);
  const Int uplocal = q * max(0, (q - 1) / 2),
            upoutside = z * max(Int(0), (z - 1) / 2);
  const Int insideLo = max(0, q - (n + 1) / 2), insideHi = max(0, (q - 1) / 2);
  const Int outsideLo = max(0, q - (n - 1) / 2), outsideHi = q / 2;
  const Int bl = max({Int(0), w - 3 * k * z + 3 * choose2(z) - upoutside,
                      q * insideLo, edges - z * outsideHi});
  const Int bh =
      min({w, uplocal, w - 3 * k * z + 3 * choose2(z), edges - z * outsideLo});
  Range v = {max({Int(0), ceilDiv(bl, 3), bl - w + m.lo, m.lo - z * 3 * k}),
             min({choose3(q), bh, m.hi - ceilDiv(w - bh, 3)})};
  // The matching degrees have one known sum in each root-partner class.
  vector<Range> degree;
  Range raw = {INT64_MAX, 0};
  for (Int B = bl; B <= bh; B++) {
    auto left = groupedCubic(q, B, insideLo, insideHi),
         right = groupedCubic(z, edges - B, outsideLo, outsideHi);
    Range rr = {left.lo + right.lo, left.hi + right.hi};
    degree.push_back(rr);
    raw.lo = min(raw.lo, rr.lo);
    raw.hi = max(raw.hi, rr.hi);
  }
  Int minJ = max({ceilDiv(raw.lo, 5), raw.lo - d.hi, Int(0)});
  Range b = {max({Int(0), 10 * ceilDiv(raw.lo, 5) - f.hi, 10 * raw.lo - x.hi}),
             min(10 * L - x.lo, 10 * raw.hi)};
  // The feasible raw rooted-label interval moves to the right as count
  // increases. Sliding extrema cover every total in that interval without
  // rescanning it.
  deque<Int> low, high;
  vector<Range> binsV(v.hi + 1, {1, 0});
  Int next = bl;
  for (Int count = v.lo; count <= v.hi; count++) {
    Int first = max(count, bl), last = min({bh, 3 * count, count + w - m.lo});
    while (next <= last) {
      while (!low.empty() && degree[next - bl].lo <= degree[low.back() - bl].lo)
        low.pop_back();
      while (!high.empty() &&
             degree[next - bl].hi >= degree[high.back() - bl].hi)
        high.pop_back();
      low.push_back(next);
      high.push_back(next);
      next++;
    }
    while (!low.empty() && low.front() < first)
      low.pop_front();
    while (!high.empty() && high.front() < first)
      high.pop_front();
    if (low.empty() || high.empty())
      continue;
    const Int rlo = degree[low.front() - bl].lo,
              rhi = degree[high.front() - bl].hi;
    const Int j = max({Int(0), ceilDiv(rlo, 5), rlo - d.hi});
    const Int transversal = min(max(0, q - 3) * count, (n - 6) * count + last);
    const Int spoiled =
        (q < 6 ? 0 : transversal + (3 * count - first) * max(0, (q - 4) / 2));
    // Each six-set contributes at least half its labeled H incidences to its
    // loss.
    const Int allInc =
        std::max(Int(0), (n - 6 + 3 * (k - 2)) * m.lo - (k - 3) * w);
    const Int missing = std::max(
        {Int(0), allInc - spoiled,
         (n - 6 + 3 * (k - 2)) * (m.lo - count) - (k - 3) * (w - first)});
    const Int contained = std::max(Int(0), (n - 6 - 3 * z) * count + first);
    Int outsideLoss=ceilDiv(missing,2), insideLoss=ceilDiv(contained,2);
#ifdef WILD_NUMBER_SIX_FACETS
    // Each alternating six-cycle in Q contains six length-two paths. Each
    // such path pins its color pair and belongs to at most one six-cycle.
    const Int maxInsideDuplicates=min(choose3(q)/2,4*rhi/5);
    // A cycle outside Q hits an omitted vertex; each such vertex lies on at
    // most one cycle for each unordered color pair.
    const Int maxOutsideDuplicates=min(z*w,4*(L-rlo)/5);
    outsideLoss=subdivisionLoss(missing,max(Int(0),d.lo-maxInsideDuplicates));
    insideLoss=subdivisionLoss(contained,max(Int(0),d.lo-maxOutsideDuplicates));
#endif
    binsV[count] = {
        max({Int(0), b.lo, 10 * j - spoiled, 10 * ceilDiv(rlo, 5) - f.hi,
             10 * rlo - x.hi + outsideLoss}),
        min(b.hi, 10 * rhi - insideLoss)};
  }
  // Subsequent recursive steps also use the hull over all feasible rooted
  // counts.
  Range tight = {INT64_MAX, INT64_MIN};
  for (auto row : binsV)
    if (row.lo <= row.hi) {
      tight.lo = min(tight.lo, row.lo);
      tight.hi = max(tight.hi, row.hi);
    }
  b = tight;
  return {{v, raw, minJ, b}, std::move(binsV)};
}
