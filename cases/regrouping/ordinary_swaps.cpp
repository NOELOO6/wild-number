// Count root-clear K15 layouts with a unique singly closed pair of triples.
#include <array>
#include <bit>
#include <fstream>
#include <iostream>

using Mask = unsigned;
using Layout = std::array<Mask, 5>;

struct Census {
    std::array<Mask, 1 << 16> closers{};
    unsigned layouts = 0, candidates = 0, trapped = 0;
    static constexpr Mask root = 1u << 15;

    bool read(std::istream& input) {
        std::array<Mask, 16> used{};
        for (unsigned color = 0; color < 15; ++color) {
            std::array<int, 16> partner{};
            for (int& value : partner)
                if (!(input >> value) || value < 0 || value >= 16) return false;
            std::array<Mask, 8> edges{};
            unsigned count = 0;
            for (int v = 0; v < 16; ++v) {
                int w = partner[v];
                if (w == v || partner[w] != v || (used[v] & (1u << w))) return false;
                used[v] |= 1u << w;
                if (v < w) edges[count++] = (1u << v) | (1u << w);
            }
            for (unsigned a = 0; a < 8; ++a) {
                for (unsigned b = 0; b < a; ++b) {
                    Mask four = edges[a] | edges[b];
                    closers[four] |= 1u << color;
                    for (unsigned c = 0; c < b; ++c) closers[four | edges[c]] |= 1u << color;
                }
            }
        }
        return true;
    }

    bool wins(const Layout& blocks) const {
        for (int i = 0; i < 5; ++i) {
            if (closers[blocks[i] | root]) return false;
            for (int j = 0; j < i; ++j)
                if (closers[blocks[i] | blocks[j]]) return false;
        }
        return true;
    }

    void inspect(Layout blocks) {
        ++layouts;
        int first = -1, second = -1;
        for (int i = 0; i < 5; ++i) {
            if (closers[blocks[i] | root]) return;
            for (int j = 0; j < i; ++j) {
                Mask colors = closers[blocks[i] | blocks[j]];
                if (!colors) continue;
                if (first >= 0 || std::popcount(colors) != 1) return;
                first = i;
                second = j;
            }
        }
        if (first < 0) return;
        ++candidates;
        for (int i : {first, second}) {
            for (int j = 0; j < 5; ++j) {
                if (j == first || j == second) continue;
                for (Mask x = blocks[i]; x; x &= x - 1) {
                    for (Mask y = blocks[j]; y; y &= y - 1) {
                        Mask change = (x & -x) | (y & -y);
                        blocks[i] ^= change;
                        blocks[j] ^= change;
                        bool good = wins(blocks);
                        blocks[i] ^= change;
                        blocks[j] ^= change;
                        if (good) return;
                    }
                }
            }
        }
        ++trapped;
    }

    void visit(Mask remaining, int level, Layout& blocks) {
        if (!remaining) {
            inspect(blocks);
            return;
        }
        Mask first = remaining & -remaining;
        for (Mask x = remaining ^ first; x; x &= x - 1) {
            Mask second = x & -x;
            for (Mask y = x ^ second; y; y &= y - 1) {
                blocks[level] = first | second | (y & -y);
                visit(remaining ^ blocks[level], level + 1, blocks);
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    std::ifstream input(argv[1]);
    Census census;
    if (!census.read(input)) return 1;
    Layout blocks{};
    census.visit(Census::root - 1, 0, blocks);
    std::cout << census.layouts << " layouts, " << census.candidates << " eligible, "
              << census.trapped << " without a winning swap\n";
}
