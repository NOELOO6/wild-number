// Two distinct colors induce two edge-disjoint partial matchings on Q vertices.
// Tabulate pairs of six-point supports by their intersection size.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>

using Polynomial = std::array<int, 4*4*7>;
int index(int a, int b, int h) { return (4*a+b)*7+h; }

struct Term { int a, b, common, count; };
struct Component {
    int vertices, firstEdges, secondEdges;
    std::vector<Term> terms;
};

Component component(int vertices, int firstColor, bool cycle) {
    int length = vertices-1+int(cycle);
    Polynomial total{};
    for (int first = 0; first <= 1; ++first) {
        std::array<Polynomial,2> state{};
        state[first][index(first*(firstColor==0), first*(firstColor==1), 0)] = 1;
        for (int pos = 1; pos < length; ++pos) {
            int color = (firstColor+pos)%2;
            std::array<Polynomial,2> next{};
            for (int last = 0; last <= 1; ++last)
                for (int a = 0; a <= 3; ++a) for (int b = 0; b <= 3; ++b)
                    for (int h = 0; h <= 6; ++h) {
                        int count = state[last][index(a,b,h)];
                        if (!count) continue;
                        next[0][index(a,b,h)] += count;
                        if (a+1-color <= 3 && b+color <= 3 && h+last <= 6)
                            next[1][index(a+1-color,b+color,h+last)] += count;
                    }
            state = next;
        }
        for (int last = 0; last <= 1; ++last) {
            int wrap = last*first*int(cycle);
            for (int a = 0; a <= 3; ++a) for (int b = 0; b <= 3; ++b)
                for (int h = 0; h+wrap <= 6; ++h)
                    total[index(a,b,h+wrap)] += state[last][index(a,b,h)];
        }
    }
    int firstEdges = (length+1-firstColor)/2;
    Component part{vertices, firstEdges, length-firstEdges, {}};
    for (int a = 0; a <= 3; ++a) for (int b = 0; b <= 3; ++b)
        for (int h = 0; h <= 6; ++h)
            if (int count = total[index(a,b,h)])
                part.terms.push_back({a,b,h,count});
    return part;
}

Polynomial multiply(const Polynomial& old, const Component& part) {
    Polynomial next{};
    for (int a = 0; a <= 3; ++a) for (int b = 0; b <= 3; ++b)
        for (int h = 0; h <= 6; ++h) {
            int count = old[index(a,b,h)];
            if (!count) continue;
            for (auto term : part.terms)
                if (a+term.a <= 3 && b+term.b <= 3 && h+term.common <= 6)
                    next[index(a+term.a,b+term.b,h+term.common)] += count*term.count;
        }
    return next;
}

struct Census {
    int size;
    std::vector<Component> parts;
    std::map<std::tuple<int,int,int>,long long> upper;

    void visit(int start, int used, int a, int b, const Polynomial& choices) {
        if (a >= 3 && b >= 3) {
            int common = 2*(a+b)-used;
            long long disjoint = choices[index(3,3,0)], shared = choices[index(3,3,3)];
            long long value = 100*(size/3-3)*disjoint
                + ((size-9)*(size-10)*(size-11)/6)*shared;
            auto& bound = upper[{a,b,common}];
            bound = std::max(bound,value);
        }
        for (int j = start; j < int(parts.size()) && used+parts[j].vertices <= size; ++j) {
            const auto& part = parts[j];
            visit(j,used+part.vertices,a+part.firstEdges,b+part.secondEdges,
                  multiply(choices,part));
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int size = std::stoi(argv[1]);
    if (size != 18 && size != 24) return 2;
    Census census{size,{},{}};
    for (int q = 2; q <= size; ++q) {
        census.parts.push_back(component(q,0,false));
        if (q%2 == 0) census.parts.push_back(component(q,1,false));
        if (q >= 4 && q%2 == 0) census.parts.push_back(component(q,0,true));
    }
    Polynomial empty{};
    empty[0] = 1;
    census.visit(0,0,0,0,empty);
    for (auto [key,value] : census.upper) {
        auto [a,b,common] = key;
        std::cout << a << ' ' << b << ' ' << common << ' ' << value << '\n';
    }
}
