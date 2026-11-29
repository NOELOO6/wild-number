#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

// Probabilities are enclosed by integers in units of 10^-8.
// The replay enables the signed-overflow sanitizer and stops on any violation.
using I = std::int64_t;
constexpr I scale = 100000000;
struct Design {
  bool active = false;
  I excess = 0, deficit = 0, reserved = 0;
};
struct Range {
  I lo = 1, hi = 0;
  bool feasible() const { return lo <= hi; }
};
I C2(I n) { return n * (n - 1) / 2; }
I C3(I n) { return n * (n - 1) * (n - 2) / 6; }
I ceil_div(I a, I b) { return a / b + (a % b > 0); }
I floor_div(I a, I b) { return a / b - (a % b < 0); }
I cap(I q, I k) { return std::min(C3(q), k * C2(q) / 3); }
// Extremal sums of squares of integers with fixed sum and common bounds.
I min_squares(I count, I sum) {
  I d = sum / count, extra = sum % count;
  return count * d * d + extra * (2 * d + 1);
}
I max_squares(I count, I sum, I d, I D) {
  if (d == D)
    return count * d * d;
  I extras = sum - count * d, high = extras / (D - d), r = extras % (D - d);
  return count * d * d + high * (D * D - d * d) + r * (2 * d + r);
}
// Labeled rooted triples contained in an arbitrary q-subset of the free
// vertices.
Range labeled(I n, I roots, I q) {
  I k = n - q, baseline = C2(n) - 3 * ((n - 1) / 2) * k;
  I lo = std::max(
      {I(0), baseline + 2 * C2(k), q * std::max(I(0), q - (n + 1) / 2)});
  I hi = std::min(C2(q), baseline + 3 * C2(k));
  return {roots * lo, roots * hi};
}
// Enclose the truncated inclusion-exclusion remainder, indexed by the number
// of distinct forbidden triples. An empty interval denotes an impossible count.
std::vector<Range> layer(I n, I roots, I q, I j,
                         const std::vector<Range> &child, bool incidence, Design design) {
  I k = 3 * roots, base_high = std::min(C2(q - 1), k * (q - 1) / 2);
  I base_low = ceil_div(std::max(I(0), roots * (3 * ((n - 1) / 2) - 3 * (n - q))), 3);
  auto labels = labeled(n, roots, q);
  std::vector<Range> result(cap(q, k) + 1);
  for (I a = 0; a < I(result.size()); ++a) {
    I d = base_low, D = base_high, K = k;
    if (incidence) {
      // A label has multiplicity at most three. Its deficit from one or
      // three at any vertex or pair cannot exceed the whole region's.
      d = std::max(d, roots * (3*((n-1)/2)-3*(n-q)) - (labels.hi-a));
      D = std::min(D, (k*(q-1)/2 + 3*a-labels.lo)/3);
      K = std::min(K, (k + 3*a-labels.lo)/3);
    }
    if (design.active) {
      // Global excess above one and deficit below three also bound each region.
      if (a + design.excess < labels.lo || 3*a - design.deficit > labels.hi)
        continue;
      d = std::max(d, 3*((n-1)/2) - 3*(n-q) - design.excess);
      D = std::min(D, (k*(q-1)/2 + design.deficit)/3);
      K = std::min(K, (k + design.deficit)/3);
    }
    if (d > D || 3*a > C2(q)*K || a < ceil_div(labels.lo, 3) || a > labels.hi || 3 * a < q * d ||
        3 * a > q * D)
      continue;
    if (!a) {
      result[a] = {scale, scale};
      continue;
    }
    I low = std::max(I(0), a - 3 * D + 2);
    I high =
        std::min(I(child.size()) - 1, a - std::max(I(1), 3 * d - 3 * K + 1));
    // The expected number after removing a uniform member, multiplied by a, is
    // the number of ordered disjoint pairs of triples.
    I meanlo = std::max(a * low, a * (a - 1) - max_squares(q, 3 * a, d, D) +
                                     min_squares(C2(q), 3 * a));
    I meanhi = std::min(a * high, a * (a - 1) - min_squares(q, 3 * a) +
                                      max_squares(C2(q), 3 * a, 0, K));
    if (incidence && q >= 6) {
      I pair_squares = max_squares(C2(q), 3*a, 0, K);
      // At one root every pair has at most three labels, so at least
      // labels.lo distinct pairs occur in the region's triples.
      if (roots == 1)
        pair_squares = std::min(pair_squares, 12*a-3*labels.lo);
      I num = 18*a*a + (q-1)*(q-6)*pair_squares;
      meanlo = std::max(meanlo, a*(a-1) - floor_div(num, 4*(q-1)));
      meanhi = std::min(meanhi, a*(a-1) - min_squares(q,3*a) + pair_squares);
    }
    if (design.active && q >= 6) {
      // Extreme nonconstant eigenvalues of the disjointness matrix on triples.
      I degree = C3(q-3), positive = q-5, negative = C2(q-4), size = C3(q);
      meanhi = std::min(meanhi, positive*a + floor_div((degree-positive)*a*a, size));
      meanlo = std::max(meanlo, -negative*a + ceil_div((degree+negative)*a*a, size));
    }
    if (meanlo > meanhi)
      continue;
    while (low <= high && !child[low].feasible())
      ++low;
    while (low <= high && !child[high].feasible())
      --high;
    if (low > high)
      continue;
    meanlo = std::max(meanlo, a * low);
    meanhi = std::min(meanhi, a * high);
    if (meanlo > meanhi)
      continue;
    // Use the two endpoints only to select a slope. Check the intercept
    // at every feasible integer before applying the disjoint-pair mean.
    I slope = high > low ? ((child[high].lo + child[high].hi) -
                            (child[low].lo + child[low].hi)) /
                               (2 * (high - low))
                         : 0;
    I lower_slope = high > low ? (child[high].lo-child[low].lo)/(high-low) : 0;
    I upper_slope = high > low ? (child[high].hi-child[low].hi)/(high-low) : 0;
    I den = (j+1)*C3(q), blocks = design.active ? (q-design.reserved)/3 : q/3;
    Range best{std::numeric_limits<I>::min(), std::numeric_limits<I>::max()};
    for (I r : {slope, I(0), lower_slope, upper_slope, 3*lower_slope/4,
                5*lower_slope/4, 3*upper_slope/4, 5*upper_slope/4}) {
      I l = std::numeric_limits<I>::max(), h = std::numeric_limits<I>::min();
      for (I v = low; v <= high; ++v)
        if (child[v].feasible()) {
          l = std::min(l, child[v].lo - r*v);
          h = std::max(h, child[v].hi - r*v);
        }
      best.lo = std::max(best.lo, scale-ceil_div(blocks*(a*h+r*(r<0 ? meanlo : meanhi)), den));
      best.hi = std::min(best.hi, scale-floor_div(blocks*(a*l+r*(r<0 ? meanhi : meanlo)), den));
      if (!design.active)
        break;
    }
    result[a] = best;
  }
  return result;
}
std::vector<Range> avoidance(I n, I roots, I q, bool incidence, Design design) {
  if (q < 3) return {{scale, scale}};
  std::vector<Range> best(cap(q, 3 * roots) + 1, {0, scale});
  // Each truncation starts at one. Odd and even depths supply independent
  // lower and upper bounds on the same avoidance probability.
  I blocks = design.active ? (q-design.reserved)/3 : q/3;
  if (!blocks)
    return std::vector<Range>(best.size(), {scale, scale});
  for (I depth = 1; depth <= std::min(I(10), blocks); ++depth) {
    std::vector<Range> arr(cap(q - 3 * depth, 3 * roots) + 1, {scale, scale});
    for (I j = depth - 1; j >= 0; --j)
      arr = layer(n, roots, q - 3 * j, j, arr, incidence, design);
    for (std::size_t i = 0; i < best.size(); ++i) {
      if (!arr[i].feasible())
        best[i] = {scale + 1, -1};
      else if (depth % 2)
        best[i].lo = std::max(best[i].lo, arr[i].lo);
      else
        best[i].hi = std::min(best[i].hi, arr[i].hi);
    }
  }
  return best;
}
int main(int argc, char **argv) {
  bool incidence = argc == 5 && std::string(argv[4]) == "--incidence";
  Design design;
  design.active = (argc == 7 || argc == 8) && std::string(argv[4]) == "--design";
  if (argc != 4 && !incidence && !design.active)
    return 2;
  I n = std::stoll(argv[1]), r = std::stoll(argv[2]), q = std::stoll(argv[3]);
  if (n < 9 || n > 75 || n % 2 != 1 || r < 1 || r > 2 || q < 0 || q > n ||
      (q % 3 != 0 && !incidence && !design.active))
    return 2;
  if (design.active) {
    I lo = std::stoll(argv[5]), hi = std::stoll(argv[6]), w = C2(n);
    design.reserved = argc == 8 ? std::stoll(argv[7]) : q%3;
    if (r != 1 || 3*lo < w || lo > hi || hi > w || design.reserved < 0 ||
        design.reserved > q || (q-design.reserved)%3 != 0)
      return 2;
    design.excess = w-lo;
    design.deficit = 3*hi-w;
  }
  auto a = avoidance(n, r, q, incidence || design.active, design);
  for (std::size_t i = 0; i < a.size(); ++i)
    std::cout << i << ' ' << a[i].lo << ' ' << a[i].hi << '\n';
}
