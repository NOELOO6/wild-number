"""Pairing budgets for protecting prescribed colors on a one-failure layout."""
from argparse import ArgumentParser
from pathlib import Path
import re

from repair_distribution import distribution, pairings, ROOT_MARGINS


def budget(n, ppm):
    counts = distribution(n, 2)
    population = pairings(n + 1)
    all_failed = sum(counts.values())
    threshold = 2 * ppm * population
    protected = (threshold - 1) // (1_000_000 * all_failed)

    def allowed(repairs):
        weak = sum(k for (r, _), k in counts.items() if r < repairs)
        return 1_000_000 * (protected * all_failed + (n - protected) * weak) < threshold
    repairs = max(r for r, _ in counts if allowed(r))
    assert protected < n and allowed(repairs) and not allowed(repairs + 1)
    return protected, repairs


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--margins", type=Path, help="check the actual two-region replay output")
    args = parser.parse_args()
    if args.margins:
        rows = re.findall(r"^K(\d+): (\d+) per million, worst m=\d+$",
                          args.margins.read_text(), re.M)
        observed = {int(n): int(margin) for n, margin in rows}
        assert len(rows) == len(observed) == len(ROOT_MARGINS)
        assert all(observed[n] >= ppm for n, ppm in ROOT_MARGINS.items())
    for n, ppm in ROOT_MARGINS.items():
        print(n, *budget(n, ppm))
