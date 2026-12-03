"""Exact one-matching contributions to socket-pair moments in a nine-point frame."""

from fractions import Fraction
from functools import cache
from math import comb, prod


@cache
def pairings(n):
    return 0 if n % 2 else prod(range(1, n, 2))


@cache
def attached(hub, triples, root):
    """All ordinary triples and the optional root attach to the merged hub."""
    total = pairings(hub + 3 * triples + root)
    for j in range(triples + 1):
        for r in range(root + 1):
            if (j, r) != (triples, root):
                total -= (comb(triples, j) * attached(hub, j, r)
                          * pairings(3 * (triples - j) + root - r))
    return total


@cache
def closed_cells(hubs, triples, root):
    if not hubs:
        return int(triples == 0 and root == 0)
    return sum(comb(triples, j) * attached(hubs[0], j, r)
               * closed_cells(hubs[1:], triples - j, root - r)
               for j in range(triples + 1) for r in range(root + 1))


def direct(hubs, triples, root):
    """Independent small-instance test via all labeled perfect matchings."""
    groups = [group for group, size in enumerate(hubs) for _ in range(size)]
    groups.extend(len(hubs) + j for j in range(triples) for _ in range(3))
    if root:
        groups.append(len(hubs) + triples)

    def trial(remaining, edges):
        if remaining:
            a = remaining[0]
            return sum(trial(remaining[1:i] + remaining[i+1:], edges + [(a, b)])
                       for i, b in enumerate(remaining[1:], 1))
        labels = list(range(max(groups) + 1))
        for a, b in edges:
            x, y = labels[groups[a]], labels[groups[b]]
            labels = [x if c == y else c for c in labels]
        tagged = set(labels[:len(hubs)])
        return int(len(tagged) == len(hubs) and set(labels) == tagged)

    return trial(list(range(len(groups))), [])


def main():
    for hubs, j, r in [((2, 1, 1, 5), 0, 1), ((2, 1, 1, 2), 1, 1),
                        ((2, 1), 2, 1), ((2, 2), 2, 0), ((2, 1, 1, 1, 4), 0, 1)]:
        assert closed_cells(hubs, j, r) == direct(hubs, j, r)
    result = []
    for k in range(2, 8):
        hubs = (2,) + (1,) * k + ((7 - k,) if k != 7 else ())
        result.append(Fraction(51 * 36 * comb(7, k) * closed_cells(hubs, 14, 1),
                               pairings(52)))
    assert result[:2] == [Fraction(32771175570505728, 22278615311177225),
                          Fraction(2419208811085824, 20496326086283047)]
    for k, cost in enumerate(result, 2):
        print("Moment", k, "same-color charge", cost)


if __name__ == "__main__":
    main()
