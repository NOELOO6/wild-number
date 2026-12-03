"""Replay the K57 forest sieve and its quadratic long-component certificates."""
from fractions import Fraction
from functools import cache
from math import ceil, comb, floor
from pathlib import Path
import gzip
import json
import os
import shutil
import subprocess
import tempfile
import argparse

from component_profiles import ABSORPTION, SETTINGS, charts, grouped
from small_components import distinct_interval

HERE = Path(__file__).resolve().parent
UNIT = 10**12
COEFFICIENT_UNIT = 10**18
QUADRATIC_UNIT = 10**7


@cache
def table(n, lo, hi, q):
    labels = comb(n, 2)
    low = distinct_interval(n, 1, n, labels, lo, q)[0]
    high = distinct_interval(n, 1, n, labels, hi, q)[1]
    rows = []
    for line in Path(f"root-{q}.txt").read_text().splitlines():
        count, lower, upper = map(int, line.split())
        if low <= count <= high and lower <= upper:
            rows.append((count, Fraction(lower, 10**8), Fraction(upper, 10**8)))
    return rows


@cache
def upper(n, lo, hi, q):
    return max(row[2] for row in table(n, lo, hi, q))


def quadratic_max(j, total, alpha, beta):
    """Maximize on integer hazard counts for a component of j triple blocks."""
    best = 0
    exterior = total - j
    for h in range(j + 1):
        for z in range(comb(exterior, 2) + 1):
            for cross in range((j - h) * exterior + 1):
                value = (alpha[0]*h + alpha[1]*z + alpha[2]*cross
                         - beta[0]*h*(h-1) - beta[1]*z*h - beta[2]*z*(z-1)
                         - beta[3]*cross*h - beta[4]*cross*z - beta[5]*cross*(cross-1))
                limit = comb(j - h, 2)
                linear = alpha[3] + beta[9] - beta[6]*h - beta[7]*z - beta[8]*cross
                # The last coordinate is a concave quadratic on [0, limit].
                if linear <= 0:
                    y = 0
                elif beta[9] == 0:
                    y = limit
                else:
                    y = min(limit, (linear + beta[9]) // (2 * beta[9]))
                best = max(best, value + y*linear - beta[9]*y*y)
    return best


def upper_line(points, mean):
    """Fit trial slopes, then enforce the upper intercept at every table entry."""
    x0, _, y0 = points[0]
    x1, _, y1 = points[-1]
    secant = (y1-y0)/(x1-x0) if x1 > x0 else 0
    sx = sum(p[0] for p in points)/len(points)
    sy = sum(float(p[2]) for p in points)/len(points)
    variance = sum((p[0]-sx)**2 for p in points)
    regression = sum((p[0]-sx)*(float(p[2])-sy) for p in points)/variance if variance else 0
    trials = {round(UNIT * float(s) * factor)
              for s in (secant, regression) for factor in (.65, .8, 1, 1.15, 1.35)}
    candidates = []
    for trial in trials | {0}:
        slope = Fraction(trial, UNIT)
        candidates.append((max(y - slope*i for i, _, y in points), slope))
    return min(candidates, key=lambda line: line[0] + line[1]*mean)


def price(n, mode, weights, proposed, hub=None, marks=2):
    """Bound the summed marked-component cost by pricing each matching individually."""
    target, rows, closures = charts(n, mode, hub, marks)
    costs = [sum((weights.get(key, 0)*value for key, value in chart.items()), Fraction(0))
             for _, chart in rows]
    if callable(proposed):
        proposed = proposed(target, rows, closures, costs)
    prices = list(map(Fraction, proposed))
    if len(prices) != len(target) or any(p > 0 for p in prices[-closures:]):
        raise ValueError("invalid closure prices")
    prices[0] = max(cost - sum(x*y for x, y in zip(row[1:], prices[1:]))
                    for cost, (row, _) in zip(costs, rows))
    value = sum(x*y for x, y in zip(prices, target))
    if value < 0 or any(sum(x*y for x, y in zip(row, prices)) < cost
                        for (row, _), cost in zip(rows, costs)):
        raise ValueError("individual matching exceeds its price")
    return value


def triple_moments(n, m, j, probability, chart):
    """Total rates with one prescribed forbidden triple inside or outside the component."""
    labels = comb(n, 2)
    inside = outside = Fraction(0)
    for (_, root_edge, inner_edge), values in chart.items():
        if root_edge and inner_edge:
            count = labels
        elif root_edge or inner_edge:
            count = 3*m - labels
        else:
            count = (n-6)*m + labels
        inside += probability * count * values.get((j, 1), 0)
        outside += probability * count * values.get((j, 0), 0)
    return inside, outside


def coefficients(n, lo, hi, proposal, dual, double_through=2, hub=None, cancellation=Fraction(0), marks=2):
    t = n//3
    if hub is not None and (n != 51 or marks not in (2, 3) or hub not in ("forward", "reverse") or not 0 <= cancellation <= 1):
        raise ValueError("invalid six-point hub parameters")
    def inverse_triple_probability(q):
        if hub == "forward":
            return Fraction(comb(q,3), q//3-marks)
        return comb(q-1, 2)
    mid = (lo + hi)//2
    if n % 6 != 3 or set(proposal) != set(map(str, range(3, t//2 + 1))):
        raise ValueError("incomplete component sizes")

    p = [Fraction(1)]
    for i in range(4):
        p.append(p[-1] * Fraction(t-i, comb(n-3*i, 3)))
    _, unmarked = grouped(n, (0,), hub, marks)
    mass = {j: n*v for (j, _), v in next(iter(unmarked.values())).items()}
    _, triple = grouped(n, (0, 1), hub, marks)
    _, six = grouped(n, (0, 1, 1), hub, marks)
    weights = {key: {} for key in SETTINGS}
    raw_first = [Fraction(0)]*8
    baseline = [Fraction(0), Fraction(0)]

    for j, mass_j in sorted(mass.items()):
        q = n - 3*j
        inside = j-marks if hub == "reverse" else j
        component_size = t-j if hub == "reverse" else j
        rule = proposal[str(max(3,inside))]
        alpha, beta, slopes = (rule[key] for key in ("alphaI", "betaI", "slopeI"))
        if (len(alpha), len(beta), len(slopes)) != (4, 10, 4):
            raise ValueError("incorrect quadratic dimensions")
        if (any(a < 0 or a > QUADRATIC_UNIT for a in alpha) or min(beta) < 0
                or max(slopes) > 0):
            raise ValueError("incorrect quadratic signs")
        denominator = max(QUADRATIC_UNIT, quadratic_max(inside, t-marks if hub else t, alpha, beta))
        _, exterior = triple_moments(n, mid, j, p[1], triple)
        intercept, upper_slope = upper_line(table(n, lo, hi, q), exterior*inverse_triple_probability(q)/mass_j)

        multiplier = (1-cancellation + cancellation*Fraction(component_size, t-marks)
                      if hub else 1 + (j <= double_through))
        intercept *= multiplier
        upper_slope *= multiplier

        # Location 0 is an inner rooted triple. Locations 1, 2 and 3 describe
        # a marked six-set with zero, one or two blocks inside the component.
        for a in range(4):
            remaining = q if a == 0 else q - 3*(3-a)
            weight = Fraction(alpha[a], denominator)
            slope = Fraction(slopes[a], UNIT)
            lower = min(floor((weight*p_lo - slope*i)*UNIT)
                        for i, p_lo, _ in table(n, lo, hi, remaining))
            constant = multiplier * Fraction(lower, UNIT)
            slope *= multiplier
            if constant < 0:
                raise ValueError("negative first-moment constant")
            if a == 0:
                # Baseline is affine in m. Evaluate at 0 and 1 for its coefficients.
                for m in (0, 1):
                    inside, outside = triple_moments(n, m, j, p[1], triple)
                    baseline[m] += mass_j*intercept + upper_slope*outside*inverse_triple_probability(q)
                    baseline[m] -= inside*constant
                weights["HH"][j, 1, 0, 1] = -slope*inverse_triple_probability(q)
            else:
                for root in (0, 1):
                    for inner in range(4):
                        rate = sum(v for (size, mask), v in six.get((0, root, inner), {}).items()
                                   if size == j and mask.bit_count() == a-1)
                        raw_first[4*root + inner] += constant*rate
                weights["J"][j, a-1, 0, 3-a] = constant
                weights["badJ"][j, a-1, 0, 3-a] = constant
                weights["JH"][j, a-1, 0, 4-a] = -slope*inverse_triple_probability(remaining)

            for b in range(a + 1):
                charge = multiplier * Fraction(beta[a*(a+1)//2+b], denominator)
                if a == 0:
                    weights["HH"][j, 1, 1, 0] = charge*upper(n, lo, hi, q)
                elif b == 0:
                    weights["JH"][j, a-1, 1, 3-a] = charge*upper(n, lo, hi, remaining)
                else:
                    for mode, planted in (("W", 3), ("JJ", 4)):
                        for outside in range(min(planted, q//3) + 1):
                            value = charge*upper(n, lo, hi, q-3*outside)/(1 + (a != b))
                            weights[mode][j, a-1, b-1, outside] = value
                            weights[mode][j, b-1, a-1, outside] = value

    result = [ceil(baseline[0]*COEFFICIENT_UNIT), ceil((baseline[1]-baseline[0])*COEFFICIENT_UNIT)]
    factors = {"J": 10*p[2], "badJ": p[2], "HH": p[2], "JH": 10*p[3], "JJ": 100*p[4], "W": p[3]}
    for mode, factor in factors.items():
        result.append(ceil(price(n, mode, weights[mode], dual[mode], hub, marks)*factor*COEFFICIENT_UNIT))
    result.extend(floor(value*10*p[2]*COEFFICIENT_UNIT) for value in raw_first)
    return result


def write_avoidance_tables(n, paired_band):
    for q in range(3, n+1, 3):
        path = Path(f"root-{q}.txt")
        cmd = ["./avoidance", str(n), "1", str(q)]
        with path.open("w") as out:
            subprocess.run([*cmd, "--incidence"], stdout=out, check=True)
        if paired_band:
            _, start, end = paired_band
            design = subprocess.check_output([*cmd, "--design", str(start), str(end)], text=True)
            old = path.read_text().splitlines()
            with path.open("w") as out:
                for a, b in zip(old, design.splitlines(), strict=True):
                    i, lower, upper = map(int, a.split())
                    j, design_lower, design_upper = map(int, b.split())
                    assert i == j
                    print(i, max(lower, design_lower), min(upper, design_upper), file=out)


def replay(n, winning_through=None, near_margin=None, min_shore=3, near_through=None, paired_band=None):
    cxx = os.environ.get("CXX", "c++")
    flags = ["-O3", "-Wall", "-Wextra", "-fsanitize=undefined", "-fno-sanitize-recover=all"]
    with tempfile.TemporaryDirectory() as directory:
        # Keep generated tables and executable files outside the source tree.
        os.chdir(directory)
        subprocess.run([cxx, "-std=c++17", *flags, str(ABSORPTION/"avoidance.cpp"), "-o", "avoidance"],
                       check=True)
        write_avoidance_tables(n, paired_band)
        if n == 57:
            shutil.copyfile(HERE/"region-prices.txt", "region-prices.txt")
            with gzip.open(HERE/"component-prices.json.gz", "rt") as certificate:
                rules = json.load(certificate)
        else:
            # These signed planes are rechecked against every local matching type at n.
            prices = []
            if winning_through is not None or near_margin is not None or paired_band:
                prices = [line for line in (HERE/"region-prices.txt").read_text().splitlines()
                          if int(line.split()[0]) <= n]
            Path("region-prices.txt").write_text("".join(line+"\n" for line in prices))
            with gzip.open(HERE/"near-component-prices.json.gz", "rt") as certificate:
                rules = json.load(certificate)[str(n)]
        shore_prices = {}
        if min_shore > 3:
            with gzip.open(HERE/"shore-prices.json.gz", "rt") as certificate:
                shore_prices = json.load(certificate)[str(min_shore-1)]
        with Path("long-bounds.txt").open("w") as out:
            for rule in rules:
                lo, hi = rule["lo"], rule["hi"]
                bands = [(lo, hi)]
                if winning_through is not None:
                    upper = min(hi, winning_through)
                    bands = [(start, min(start+9, upper)) for start in range(lo, upper+1, 10)]
                elif paired_band:
                    _, start, end = paired_band
                    bands = [(m, min(m+2, hi, end)) for m in range(max(start, lo), min(end, hi)+1, 3)]
                elif near_margin is not None:
                    width = 10 if near_through is not None else 25
                    upper = min(hi, near_through) if near_through is not None else hi
                    bands = [(start, min(start+width-1, upper)) for start in range(lo, upper+1, width)]
                dual = shore_prices[f"{lo}-{hi}"] if shore_prices else rule["dual"]
                for start, end in bands:
                    values = coefficients(n, start, end, rule["rules"], dual, min_shore-1)
                    print(start, end, *values, file=out)
        print(f"Checked {len(rules)} long-component price systems.", flush=True)
        subprocess.run([cxx, "-std=c++20", *flags, str(HERE/"check.cpp"), "-o", "check"], check=True)
        args = ["./check", str(n)]
        if winning_through is not None:
            args += ["--winning-through", str(winning_through)]
        if near_margin is not None:
            args += ["--near-margin", str(near_margin)]
        if near_through is not None:
            args.append(str(near_through))
        if paired_band:
            args += ["--paired-band", *map(str, paired_band)]
        subprocess.run(args, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, choices=(39, 45, 51, 57), default=57, nargs="?")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--winning-through", type=int, metavar="M",
                        help="at order 51, certify fully connected layouts through M distinct rooted triples")
    modes.add_argument("--near-margin", type=int, metavar="PPM",
                       help="certify short-cut avoidance minus half the long-component charge")
    modes.add_argument("--paired-band", type=int, nargs=3, metavar=("PPM", "FIRST", "LAST"),
                       help="certify three halves of short-cut avoidance minus half the long charge")
    parser.add_argument("--min-shore", type=int, choices=(3, 4, 5), default=3,
                        help="charge two units for every smaller component below this many triples")
    parser.add_argument("--near-through", type=int, metavar="M",
                        help="restrict the near-layout margin check to at most M distinct rooted triples")
    args = parser.parse_args()
    if args.paired_band:
        goal, first, last = args.paired_band
        if args.order != 51 or not 1 <= goal <= 1000000 or not 425 <= first <= last <= 1275:
            parser.error("invalid K51 two-failure interval or goal")
    if args.near_through is not None and (args.near_margin is None or not 425 <= args.near_through <= 1275):
        parser.error("--near-through requires --near-margin and 425 <= M <= 1275")
    if args.min_shore > 3 and args.near_margin is None:
        parser.error("--min-shore requires --near-margin")
    if args.winning_through is not None and (args.order != 51 or not 425 <= args.winning_through <= 1275):
        parser.error("--winning-through requires order 51 and 425 <= M <= 1275")
    if args.near_margin is not None and (args.order != 51 or not 1 <= args.near_margin <= 1000000):
        parser.error("--near-margin requires order 51 and a positive target in millionths")
    replay(args.order, args.winning_through, args.near_margin, args.min_shore, args.near_through, args.paired_band)
