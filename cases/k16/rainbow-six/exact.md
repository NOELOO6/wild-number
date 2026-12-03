# The wild number of every minimum proper coloring of K16 is ten

In every proper edge coloring of the complete graph on sixteen vertices using fifteen colors, a set of ten wild edges makes every color connected. The universal lower bound gives at least ten for each such coloring. This proves the K16 case of the conjecture of Dawkins, Nappo, Tong and Zimbizi by exhaustive search. [Original conjecture, §6](https://arxiv.org/html/2610.22142v1#S6) · [Lean lower bound](../../../verification/exact/UniversalLower.lean)

## Reduction to six vertices

Fix any vertex. Lean finds six vertices containing it whose fifteen edges use at least thirteen colors, with at most two occurrences of each color. If thirteen colors occur, two occur twice and eleven occur once. Up to bijections of the sixteen vertices and fifteen colors, the search can initialize every edge of the six-set using one of four tables. The four repeated edges form an alternating four-cycle, a five-vertex path, a four-vertex path and a separate edge, or two disjoint three-vertex paths. The exact graph theorem follows once the rich six-sets and the four initialized searches supply their upper bounds. [Graph theorem reducing to these cases](NormalizedSearch.lean) · [Exact base initialization](CanonicalBase.lean)

The fifteen-color six-set has a finite star-cover certificate in Lean. The fourteen-color six-set and the alternating four-cycle each have an exhaustive C++ search. A hypothetical counterexample therefore has only the last three shapes on its thirteen-color six-sets with two repeats. To exhaust those shapes it suffices to take the following three branches, in order.

| Choice of base | Shapes allowed on every such six-set | Verification |
| --- | --- | --- |
| A four-vertex path plus an edge occurs | All three noncycle shapes | Final table below |
| There is no such base, but two disjoint three-vertex paths occur | Five-vertex path or two three-vertex paths | All three partner configurations stop before eleven vertices. [Four-shard replay](https://github.com/NOELOO6/wild-number/actions/runs/47031719029) |
| Neither preceding base occurs | Five-vertex path only | All three partner configurations stop before eleven vertices. [Four-shard replay](https://github.com/NOELOO6/wild-number/actions/runs/47031255263) |

[Rainbow-six certificate](README.md) · [Fourteen-color replay](https://github.com/NOELOO6/wild-number/actions/runs/47019470885) · [Alternating four-cycle replay](https://github.com/NOELOO6/wild-number/actions/runs/47020301265)

## Exhausting the four-vertex path plus edge

For each missing color the six base vertices have distinct partners outside. A good partner has no edge of either repeated color to the base. A repeated color needs only two outside partners, so at most four exterior vertices are touched by either repeated color. Each missing color therefore has at least two good partners. Classify the coloring by how many good partners carry both missing colors. Two or more supply two distinct dual partners, exactly one supplies that partner and two distinct singles, and zero supplies four distinct singles. [Lean partner count](PartnerCounts.lean) · [Search and symmetry reductions](two-patterns.md)

| Selected partners | Seed order | Labeled seeds | Extensions to the next order | Extensions reaching sixteen |
| --- | ---: | ---: | ---: | ---: |
| Two duals | 8 | 1 | 309 | 0 |
| One dual and two singles | 9 | 311,149 | 93 | 0 |
| Four singles | 10 | 13,101,937 | 0 | 0 |

The two-dual search with the three noncycle shapes allowed has four compatible pairs and one seed up to symmetry. Its 309 nine-vertex extensions all fail to reach ten vertices. Allowing even the four-cycle gives 311 nine-vertex extensions, again with none to ten. In the one-dual run every ten-vertex extension fails before eleven. The four-single run covers all 44 position templates up to symmetry, and its four shards account for 3,437,229, 3,522,567, 3,022,309, 3,119,832 labeled ten-vertex seeds respectively. [One-dual replay](https://github.com/NOELOO6/wild-number/actions/runs/47031869548) · [Four-single replay](https://github.com/NOELOO6/wild-number/actions/runs/47031856344)

A separate replay also closed this base while allowing all four shapes throughout the coloring. It used the same extension code and the additional requirement that missing matching partners must exist. In the four-single case, 46,419 labeled ten-vertex seeds passed the partner checks, and none admitted the required eleventh vertex. In the one-dual case, 335,118 nine-vertex seeds produced nine ten-vertex extensions and zero eleven-vertex extensions. All four shards passed in each run. [Four-single replay with required partners](https://github.com/NOELOO6/wild-number/actions/runs/47035497522) · [One-dual replay with required partners](https://github.com/NOELOO6/wild-number/actions/runs/47033624780) · [Partner-count lemma](PartnerCounts.lean)

The search assigns every allowed color on each newly named edge. It discards an assignment when it creates an already settled six-set, supplies a seven-set with a proven endgame, violates properness, or leaves more missing matching partners in a color than the unassigned vertices can supply. A new vertex can be named by its required color at one existing vertex because that color is a perfect matching. Seven-point endgames build five disjoint triples together with a singleton. The ten edges inside the triples connect every color precisely when no union of two of these six blocks is closed by its matching. [Search source](two_cycle.cpp) · [Seven-point endgames](../../k15/endgame/) · [Fifteen-cut equivalence in Lean](BlockCutTest.lean) · [Endgame-to-graph implication in Lean](EndgameCuts.lean)

## Reproduction and scope

The final four-shard run used commit `e9652763d0fe305d479cc88012469148830dc0e1`. The following replays the exact baseline with source from that revision. The last argument lists the allowed shapes. The three outer iterations check the three partner configurations.

```sh
g++ -std=c++17 -O3 -DFULL_PROFILES cases/k16/rainbow-six/two_cycle.cpp -o /tmp/k16-two-repeat
for mode in 0 1 2; do
  for shard in 0 1 2 3; do
    /tmp/k16-two-repeat "$shard" 4 2 "$mode" 1,2,3 || exit 1
  done
done
```

Run `bash verification/graph-bounds.sh rainbow-k16` for the formal starting reduction and the graph-level endgame theorems. The finite star and profile certificates use Lean’s native evaluator. The exhaustive extension searches run in C++ and the full implication from their output uses the written argument above. K15 requires the singleton to be its prescribed added vertex. The K16 argument can choose the singleton, so K15 remains open. Related work by ariavitt classifies five obstructed rooted K15 profiles for isolated triples and investigates swaps that repair them. [Rooted K15 search](https://github.com/ariavitt/wild-number-complete-graphs/blob/main/rooted-search15.md)
