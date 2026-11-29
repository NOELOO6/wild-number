// Exhaust the perfect matchings on five triples and an auxiliary singleton.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using Row = std::array<int, 16>;
using Layout = std::array<unsigned, 5>;
using Moves = std::uint64_t;

constexpr Layout start{7, 56, 448, 3584, 28672};
constexpr Row exceptional{1,0,3,2,5,4,7,6,9,8,12,15,10,14,13,11};
constexpr Moves all_moves = (Moves{1} << 54) - 1;
constexpr unsigned six = 1u << 5;
std::array<unsigned, 65536> initial{};
std::array<Moves, 65536> after{};

void require(bool yes) {
    if (!yes) throw std::runtime_error("failed swap certificate");
}

void record(const Layout& blocks, int move) {
    int index = 0;
    auto add = [&](unsigned mask) {
        if (move < 0) initial[mask] = 1u << index++;
        else after[mask] |= Moves{1} << move;
    };
    for (auto b : blocks) add(b | (1u << 15));
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < i; ++j) add(blocks[i] | blocks[j]);
}

std::pair<unsigned, Moves> losses(const Row& row) {
    std::array<unsigned, 8> edges{};
    int count = 0;
    for (int a = 0; a < 16; ++a)
        if (a < row[a]) edges[count++] = (1u << a) | (1u << row[a]);
    unsigned before = 0;
    Moves swaps = 0;
    auto add = [&](unsigned mask) { before |= initial[mask]; swaps |= after[mask]; };
    for (int a = 0; a < 8; ++a)
        for (int b = 0; b < a; ++b) {
            unsigned four = edges[a] | edges[b];
            add(four);
            for (int c = 0; c < b; ++c) add(four | edges[c]);
        }
    return {before, swaps};
}

// Port permutations disappear on contracting each triple. The edge multiplicities
// include loops. Minimize over S2 x S3 permutations of the five triple names.
using Shape = std::array<int, 36>;
Shape shape(const Row& row, bool rooted = false) {
    Shape best;
    best.fill(16);
    std::array<int,6> label{0,1,2,3,4,5};
    do {
        if (rooted ? label[0]!=0 : (label[0]>1 || label[1]>1)) continue;
        Shape cells{};
        for (int a = 0; a < 16; ++a) {
            if (a >= row[a]) continue;
            auto [i,j] = std::minmax(label[a/3], label[row[a]/3]);
            ++cells[6*i+j];
        }
        best = std::min(best,cells);
    } while (std::next_permutation(label.begin(),label.begin()+5));
    return best;
}


struct PriceRow {
    Row failed{};
    std::array<int,54> weights{};
    std::array<std::array<int,16>,16> prices{};
    std::array<std::array<int,256>,7> bytes{};
    int base = 0, guarantee = 0;

    void read(std::istream& in, bool rooted = false) {
        for (int& v : failed) require(bool(in >> v) && 0 <= v && v < 16);
        for (int v = 0; v < 16; ++v) require(failed[v] != v && failed[failed[v]] == v);
        auto [before, damage] = losses(failed);
        require(before == (rooted ? 1u : six));
        for (int i = 0; i < (rooted ? 36 : 54); ++i) {
            require(bool(in >> weights[i]) && weights[i] >= 0);
            if ((damage >> i) & 1) require(weights[i] == 0);
        }
        for (int g = 0; g < 7; ++g)
            for (int mask = 1; mask < 256; ++mask) {
                int move = 8*g+std::countr_zero(unsigned(mask));
                bytes[g][mask] = bytes[g][mask & (mask-1)] + (move < 54 ? weights[move] : 0);
            }
        int toll = 0, opponents = 0;
        for (int a = 0; a < 16; ++a)
            for (int b = a+1; b < 16; ++b) {
                require(bool(in >> prices[a][b]));
                if (failed[a] == b) require(prices[a][b] == 0);
                toll += prices[a][b];
            }
        require(bool(in >> base >> opponents) && opponents == 14);
        int mass = std::accumulate(weights.begin(),weights.end(),0);
        int largest = *std::max_element(weights.begin(),weights.end());
        int margin = 2*mass - opponents*base - toll;
        require(margin > 0 && largest > 0);
        guarantee = (margin+largest-1)/largest;
    }

    void check(const Row& row, Moves damage) const {
        int cap = base, lost = 0;
        for (int a = 0; a < 16; ++a) {
            int b = row[a];
            if (failed[a] == b) return;
            if (a < b) cap += prices[a][b];
        }
        for (int g = 0; g < 7; ++g) lost += bytes[g][(damage >> (8*g)) & 255];
        require(lost <= cap);
    }
};

struct Census {
    std::array<PriceRow,6> certificates;
    unsigned total = 0, connected = 0, tight = 0;
    std::array<int, 4> maximum{};
    std::array<std::array<std::set<Shape>,3>,2> shapes;
    Moves repairs = all_moves ^ losses(exceptional).second;
    Shape exceptional_shape = shape(exceptional);
    std::set<Moves> patterns;

    void inspect(const Row& row) {
        ++total;
        auto [before, damage] = losses(row);
        int outer = 0, inner = 0;
        Moves ports = 0;
        bool compatible = true;
        int bit = 54;
        for (int a = 0; a < 16; ++a) {
            if (row[a] == exceptional[a]) compatible = false;
            for (int b = a+1; b < 15 && b/3 == a/3; ++b) {
                if (row[a] == b) {
                    if (a < 6) ++inner;
                    else ++outer;
                }
                if (a >= 6 && exceptional[a] != b) {
                    if (row[a] == b) ports |= Moves{1} << bit;
                    ++bit;
                }
            }
        }
        require(bit == 61);
        if (before == six) {
            require((inner == 0 || inner == 2) && outer <= 2);
            auto key = shape(row);
            shapes[inner/2][outer].insert(key);
            require(54-std::popcount(damage) == (inner ? 52-4*outer : 54));
            if (inner == 2 && outer == 2) require(key == exceptional_shape);
        }
        if (before != 0) return;
        ++connected;
        for (const auto& cert : certificates) cert.check(row,damage);
        maximum[outer] = std::max(maximum[outer], std::popcount(damage));
        if (!compatible) return;
        Moves blocked = damage & repairs;
        if (std::popcount(blocked) == 6+2*outer) {
            ++tight;
            patterns.insert(blocked | ports);
        }
    }


};

template<class Check>
void visit(Check& check, Row& row, unsigned remaining) {
        if (!remaining) {
            check.inspect(row);
            return;
        }
        int a = std::countr_zero(remaining);
        unsigned rest = remaining & (remaining-1);
        for (unsigned ys = rest; ys; ys &= ys-1) {
            int b = std::countr_zero(ys);
            row[a] = b;
            row[b] = a;
            visit(check,row, rest ^ (1u << b));
        }
    }

struct RootCensus {
    std::array<PriceRow,5> certificates;
    std::set<Shape> seen;
    unsigned total = 0, connected = 0;
    void inspect(const Row& row) {
        ++total;
        auto [before,damage] = losses(row);
        if (before == 1) seen.insert(shape(row,true));
        if (before != 0) return;
        ++connected;
        for (const auto& cert : certificates) cert.check(row,damage);
    }
};

struct Cover {
    unsigned nodes = 0;
    bool exists(Moves left, const std::vector<Moves>& available, unsigned slots) {
        ++nodes;
        if (!slots) return !left;
        if (!left || available.size() < slots) return false;
        // Every exact cover has exactly one row containing the chosen coordinate.
        std::array<int, 64> count{};
        for (Moves row : available)
            for (Moves bits = row; bits; bits &= bits-1) ++count[std::countr_zero(bits)];
        int pivot = std::countr_zero(left);
        for (Moves bits = left; bits; bits &= bits-1) {
            int x = std::countr_zero(bits);
            if (count[x] < count[pivot]) pivot = x;
        }
        if (!count[pivot]) return false;
        for (Moves row : available) {
            if (!(row & (Moves{1} << pivot))) continue;
            std::vector<Moves> next;
            for (Moves other : available)
                if (!(row & other)) next.push_back(other);
            if (exists(left ^ row, next, slots-1)) return true;
        }
        return false;
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    std::ifstream input(argv[1]);
    record(start,-1);
    for (int x = 0; x < 6; ++x)
        for (int y = 6; y < 15; ++y) {
            auto blocks = start;
            unsigned change = (1u << x) | (1u << y);
            blocks[x/3] ^= change;
            blocks[y/3] ^= change;
            record(blocks,9*x+y-6);
        }
    Census census;
    std::set<Shape> checked;
    for (auto& cert : census.certificates) {
        cert.read(input);
        checked.insert(shape(cert.failed));
    }
    require(checked.size() == 6);
    Row row{};
    visit(census,row,65535);
    require(census.total == 2027025 && census.connected == 1749600);
    require(census.maximum == std::array<int,4>{6,8,10,12});
    for (const auto& inner : census.shapes)
        for (const auto& outer : inner) require(outer.size() == 1 && checked.contains(*outer.begin()));
    require(std::popcount(census.repairs) == 44 && census.tight == 16320 && census.patterns.size() == 8272);
    std::cout << "One-failure alternatives when no swap wins:";
    for (const auto& cert : census.certificates) std::cout << ' ' << cert.guarantee;
    std::cout << '\n';
    Cover search;
    std::vector<Moves> signatures(census.patterns.begin(), census.patterns.end());
    require(!search.exists(census.repairs | (Moves{127} << 54), signatures, 5));
    std::cout << census.total << " matchings, " << census.connected << " connected, "
              << signatures.size() << " equality signatures, " << search.nodes
              << " search nodes, zero five-row covers\n";
    after.fill(0);
    for (int x = 0; x < 3; ++x)
        for (int y = 3; y < 15; ++y) {
            auto blocks = start;
            unsigned change = (1u << x) | (1u << y);
            blocks[x/3] ^= change;
            blocks[y/3] ^= change;
            record(blocks,12*x+y-3);
        }
    RootCensus rooted;
    checked.clear();
    for (auto& cert : rooted.certificates) {
        cert.read(input,true);
        checked.insert(shape(cert.failed,true));
    }
    visit(rooted,row,65535);
    require(rooted.total==2027025 && rooted.connected==1749600);
    require(checked.size()==5 && rooted.seen==checked);
    std::cout << "Rooted one-failure alternatives when no swap wins:";
    for (const auto& cert : rooted.certificates) std::cout << ' ' << cert.guarantee;
    std::cout << '\n';
}
