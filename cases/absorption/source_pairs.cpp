// Ordered pairs of colors at K35, classified by alternating cycles through the root.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint64_t;
using Matching = std::array<int, 36>;

struct ColoredPair {
    Matching first{}, second{};
    std::array<std::int64_t, 4> counts{};
};

void supports(const std::vector<Mask>& edges, int from, int need, Mask selected,
              std::vector<Mask>& result) {
    if (need == 0) {
        result.push_back(selected);
        return;
    }
    for (int j = from; j + need <= int(edges.size()); ++j)
        supports(edges, j+1, need-1, selected | edges[j], result);
}

// Return the ordinary part of every closed support with the specified root bit.
std::vector<Mask> closed(const Matching& mate, int pairs, bool root) {
    std::vector<Mask> edges, result;
    for (int i = 1; i < 36; ++i)
        if (i < mate[i])
            edges.push_back((Mask(1) << i) | (Mask(1) << mate[i]));
    supports(edges, 0, pairs-int(root), root ? Mask(1) << mate[0] : 0, result);
    return result;
}

// The reserved pair must belong to this cell and have neither of the two colors.
int choices(const ColoredPair& p, Mask cell, int size) {
    int count = size*(size-1)/2;
    while (cell) {
        int i = std::countr_zero(cell);
        cell &= cell-1;
        count -= int((cell >> p.first[i]) & 1) + int((cell >> p.second[i]) & 1);
    }
    return count;
}

void enumerate(const std::vector<int>& cycles) {
    ColoredPair p;
    int offset = 0;
    for (int half : cycles) {
        for (int j = 0; j < 2*half; j += 2) {
            int a = offset+j, b = a+1, d = offset+(j+2)%(2*half);
            p.first[a] = b; p.first[b] = a;
            p.second[b] = d; p.second[d] = b;
        }
        offset += 2*half;
    }
    auto one = closed(p.first, 3, true);
    auto two = closed(p.first, 4, false);
    auto other = closed(p.second, 4, false);
    auto far = closed(p.second, 3, false);
    for (Mask s : one) for (Mask t : other) {
        Mask common = s & t;
        if (std::popcount(common) == 2)
            p.counts[0] += choices(p, common, 2);
    }
    for (Mask s : two) {
        for (Mask t : other) {
            Mask common = s & t;
            int k = std::popcount(common);
            if (k == 2 || k == 5)
                p.counts[k == 2 ? 1 : 2] += choices(p, common, k);
        }
        for (Mask t : far)
            if ((t & s) == t)
                p.counts[3] += choices(p, s ^ t, 2);
    }
    std::cout << cycles.front();
    for (auto count : p.counts) std::cout << ' ' << count;
    std::cout << '\n';
}

void tails(std::vector<int>& cycles, int remaining, int least) {
    if (remaining == 0) enumerate(cycles);
    for (int k = least; k <= remaining; ++k) {
        cycles.push_back(k);
        tails(cycles, remaining-k, k);
        cycles.pop_back();
    }
}

int main() {
    for (int root = 2; root <= 18; ++root) {
        std::vector<int> cycles{root};
        tails(cycles, 18-root, 2);
    }
}
