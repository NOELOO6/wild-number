#!/usr/bin/env bash
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
lean_bin=$(realpath "$(command -v "${LEAN:-lean}")")
cd "$root"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
mode=${1:-all}
case "$mode" in all|k13|k15|k16|k17|k19|paired|six|eight|switches|protected|prescribed|last-colors|search-redraw|stars|six-point-trap|seven-point|pair-cuts|coupled-splits|rooted-rainbow|order-three|order-five|order-eight|six-fixed-frames|four-fixed-frames) ;; *) echo "Usage: $0 [all|k13|k15|k16|k17|k19|paired|six|eight|switches|protected|prescribed|last-colors|search-redraw|stars|six-point-trap|seven-point|pair-cuts|coupled-splits|rooted-rainbow|order-three|order-five|order-eight|six-fixed-frames|four-fixed-frames]" >&2; exit 2;; esac
"$lean_bin" --version
build_catalogue() {
    cp "$root/cases/k15/endgame/BlockCatalogue.lean" "$build/"
    gzip -dc "$root/cases/k15/endgame/graphs8.txt.gz" > "$build/graphs8.txt"
    gzip -dc "$root/cases/k15/endgame/cert43.tree.gz" > "$build/cert.tree"
    gzip -dc "$root/cases/k15/endgame/cert43.blocks.gz" > "$build/cert.blocks"
    "$lean_bin" --root="$build" -s 65536 -o "$build/BlockCatalogue.olean" "$build/BlockCatalogue.lean"
}
if [[ $mode == order-eight || $mode == all || $mode == k15 ]]; then
    "$lean_bin" --root="$root" -s 65536 "$root/cases/k15/order-four/EightOrbits.lean"
    if [[ $mode == order-eight ]]; then exit 0; fi
fi
if [[ $mode == six-fixed-frames || $mode == four-fixed-frames || $mode == all || $mode == k15 ]]; then
    "$lean_bin" --root="$root" -s 65536 -o "$build/SixFixedFrames.olean" "$root/cases/k15/six-fixed/SixFixedFrames.lean"
    if [[ $mode == six-fixed-frames ]]; then exit 0; fi
fi
if [[ $mode == four-fixed-frames || $mode == all || $mode == k15 ]]; then
    "$lean_bin" --root="$root" -s 65536 "$root/cases/k15/four-fixed/FourFixedFrames.lean"
    if [[ $mode == four-fixed-frames ]]; then exit 0; fi
fi
if [[ $mode == order-three || $mode == all || $mode == k15 ]]; then
    "$lean_bin" --root="$root" -s 65536 -o "$build/Teams.olean" "$root/cases/k15/Teams.lean"
    for name in OrderThreeCensus OrderThreeClasses OrderThreeFrames; do
        "$lean_bin" --root="$root" -s 65536 -o "$build/$name.olean" "$root/cases/k15/order-three/$name.lean"
    done
    if [[ $mode == order-three ]]; then exit 0; fi
fi
if [[ $mode == order-five || $mode == all || $mode == k15 ]]; then
    if [[ ! -e "$build/Teams.olean" ]]; then
        "$lean_bin" --root="$root" -s 65536 -o "$build/Teams.olean" "$root/cases/k15/Teams.lean"
    fi
    "$lean_bin" --root="$root" -s 65536 -o "$build/Five.olean" "$root/cases/k15/Five.lean"
    "$lean_bin" --root="$root" -s 65536 "$root/cases/k15/FiveMoving.lean"
    if [[ $mode == order-five ]]; then exit 0; fi
fi
if [[ $mode == rooted-rainbow ]]; then
    roots=${2:-5}
    case "$roots" in
      4) stars=9612; orbits=213 ;;
      5) stars=4980; orbits=44 ;;
      6) stars=4140; orbits=10 ;;
      *) echo 'Select 4, 5, or 6 candidate singletons.' >&2; exit 2 ;;
    esac
    build_catalogue
    for file in Teams Endgame; do
        "$lean_bin" -j1 -s 65536 -o "$build/$file.olean" "$root/cases/k15/$file.lean"
    done
    for file in Score39 Score40 Parity40 Score42; do
        "$lean_bin" -j1 -s 65536 -o "$build/$file.olean" "$root/cases/k15/endgame/$file.lean"
    done
    for file in RainbowSix TwoStars WinningProfiles ProfileStars; do
        "$lean_bin" -j1 -s 65536 -o "$build/$file.olean" "$root/cases/k16/rainbow-six/$file.lean"
    done
    "$lean_bin" -j1 -s 65536 -o "$build/SelectedStars.olean" "$root/cases/k15/rooted-search/SelectedStars.lean"
    "$lean_bin" -j1 -s 65536 "$root/cases/k15/rooted-search/CoverObstructions.lean"
    cat > "$build/Verify.lean" <<EOF
import SelectedStars
set_option maxRecDepth 100000
theorem selected_singletons : WildSelectedStars.noCover $roots $stars $orbits = true := by native_decide
#print axioms selected_singletons
EOF
    "$lean_bin" --root="$build" -j1 -s 65536 "$build/Verify.lean"
    exit 0
fi
if [[ $mode == coupled-splits ]]; then
    build_catalogue
    for file in Teams Endgame; do
        "$lean_bin" -j1 -s 65536 -o "$build/$file.olean" "$root/cases/k15/$file.lean"
    done
    for file in Score39 Score40 Parity40 HighDegree40 TwoCenters40 FrameOrbits40 JointBlockers40 PairedPriceCheck PairedExact40 PairedCoverage40; do
        "$lean_bin" -j1 -s 65536 -o "$build/$file.olean" "$root/cases/k15/endgame/$file.lean"
    done
    exit 0
fi

if [[ $mode == pair-cuts || $mode == all ]]; then
    "$root/verification/pair-cuts.sh" "$lean_bin" "$build"
fi
if [[ $mode == stars || $mode == six-point-trap || $mode == seven-point || $mode == all ]]; then
    "$root/verification/vertex-redraw.sh" "$lean_bin" "$build" "$mode"
fi
if [[ $mode == search-redraw || $mode == all ]]; then
    "$root/verification/search-redraw.sh" "$lean_bin" "$build"
fi
if [[ $mode == last-colors || $mode == all ]]; then
    "$root/verification/last-colors.sh" "$lean_bin" "$build"
fi
if [[ $mode == prescribed || $mode == all ]]; then
    "$root/verification/prescribed.sh" "$lean_bin" "$build"
fi
if [[ $mode == k13 || $mode == all ]]; then
    cp "$root/cases/k13/CertifiedNine.lean" "$build/"
    for ext in cnf lrat; do gzip -dc "$root/cases/k13/ninesym.$ext.gz" > "$build/ninesym.$ext"; done
    "$lean_bin" "$build/CertifiedNine.lean"
    python3 "$root/cases/k13/make_k13_formula.py" "$build/regenerated.cnf"
    cmp "$build/regenerated.cnf" "$build/ninesym.cnf"
fi
if [[ $mode == k15 || $mode == k16 || $mode == all ]]; then
    "$lean_bin" -o "$build/Delete.olean" "$root/cases/k16/Delete.lean"
    if [[ ! -e "$build/Teams.olean" ]]; then
        "$lean_bin" -o "$build/Teams.olean" "$root/cases/k15/Teams.lean"
    fi
fi
if [[ $mode == k15 || $mode == k16 || $mode == all ]]; then
    "$lean_bin" -s 65536 -o "$build/ThreeExceptions.olean" "$root/cases/k16/three-exceptions/ThreeExceptions.lean"
    "$lean_bin" -s 65536 "$root/cases/k16/three-exceptions/EveryDeletion.lean"
fi
if [[ $mode == k15 || $mode == all ]]; then
    "$lean_bin" -o "$build/WeightedSurvivor.olean" "$root/cases/k15/five-colors/WeightedSurvivor.lean"
    "$lean_bin" -s 65536 "$root/cases/k15/five-colors/Completion.lean"
    "$lean_bin" -o "$build/CheckBase.olean" "$root/cases/k15/CheckBase.lean"
    "$lean_bin" -s 65536 -o "$build/Endgame.olean" "$root/cases/k15/Endgame.lean"
    "$lean_bin" -s 65536 "$root/cases/k15/rainbow-rectangle/PairScore.lean"
    "$lean_bin" -s 65536 -o "$build/Counting.olean" "$root/cases/k15/counting/Counting.lean"
    "$lean_bin" -s 65536 "$root/cases/k15/counting/Squares.lean"
    build_catalogue
    "$lean_bin" -j1 -s 8192 -o "$build/NineOrdinary15.olean" "$root/cases/k15/pair-cuts/NineOrdinary15.lean"
    "$lean_bin" -j1 -s 8192 -o "$build/ProtectedCuts15.olean" "$root/cases/k15/pair-cuts/ProtectedCuts15.lean"
    "$lean_bin" -j1 -s 8192 -o "$build/ExteriorWeights15.olean" "$root/cases/k15/pair-cuts/ExteriorWeights15.lean"
    "$lean_bin" -j1 -s 8192 -o "$build/TwoColors15.olean" "$root/cases/k15/pair-cuts/TwoColors15.lean"
    "$lean_bin" -j1 -s 8192 "$root/cases/k15/pair-cuts/SixColors15.lean"
    "$lean_bin" -j1 -s 8192 -o "$build/OneSided15.olean" "$root/cases/k15/pair-cuts/OneSided15.lean"
    "$lean_bin" -j1 "$root/cases/k15/pair-cuts/RootFirst15.lean"
    "$lean_bin" -j1 -s 8192 "$root/cases/k15/pair-cuts/EverySeven15.lean"
    "$lean_bin" -s 65536 "$root/cases/k15/FirstTriple.lean"
    for file in Score39 Score40 Score42 Parity40 Parity41 Repartition41 Balance42 HighDegree40 TwoCenters40 FrameOrbits40 JointBlockers40 PairedPriceCheck PairedExact40; do
        "$lean_bin" -j1 -s 65536 -o "$build/$file.olean" "$root/cases/k15/endgame/$file.lean"
    done
    for file in Completion Repartition42 Sharp40 PairedCoverage40; do
        "$lean_bin" -s 65536 "$root/cases/k15/endgame/$file.lean"
    done
    for file in RainbowSix TwoStars WinningProfiles ProfileStars; do
        "$lean_bin" -j1 -s 65536 -o "$build/$file.olean" "$root/cases/k16/rainbow-six/$file.lean"
    done
    cp "$root/cases/k15/endgame/CertifiedEndgame.lean" "$build/"
    for ext in cnf lrat; do gzip -dc "$root/cases/k15/endgame/end38.$ext.gz" > "$build/end38.$ext"; done
    "$lean_bin" -s 65536 "$build/CertifiedEndgame.lean"
    python3 "$root/cases/k15/endgame/make_formula.py" "$build/regenerated38.cnf"
    cmp "$build/regenerated38.cnf" "$build/end38.cnf"
    "$lean_bin" -o "$build/HalfSplits.olean" "$root/cases/k15/HalfSplits.lean"
    "$lean_bin" -o "$build/TwoCuts.olean" "$root/cases/k15/TwoCuts.lean"
    "$lean_bin" "$root/cases/k15/pair-cuts/PrescribedCuts15.lean"
    for file in FiveTeams ThreeTeams Cyclic15 Near15 Trade HardRepair LineTrap FourChanges; do "$lean_bin" "$root/cases/k15/$file.lean"; done
    "$lean_bin" -s 65536 "$root/examples/SearchExample.lean"
    python3 "$root/cases/k15/verify_k15.py"
    python3 "$root/cases/k15/check_example.py"
    python3 "$root/cases/k15/check_four_changes.py"
    python3 "$root/cases/k15/check_seven.py"
fi
if [[ $mode == k16 || $mode == all ]]; then
    "$lean_bin" -o "$build/RainbowSix.olean" -s 65536 "$root/cases/k16/rainbow-six/RainbowSix.lean"
    "$lean_bin" -s 65536 -o "$build/TwoStars.olean" "$root/cases/k16/rainbow-six/TwoStars.lean"
    "$lean_bin" -s 65536 "$root/cases/k16/rainbow-six/SingleShape.lean"
    "$lean_bin" "$root/cases/k16/rainbow-six/RainbowFive.lean"
    "$lean_bin" -s 65536 "$root/cases/k16/four-colors/FourColors.lean"
    "$lean_bin" "$root/cases/k16/Untouched16.lean"
    "$lean_bin" "$root/cases/k16/Perfect16.lean"
    "$lean_bin" -s 65536 "$root/cases/k16/SevenSet.lean"
    "$lean_bin" -s 65536 "$root/cases/k16/SevenMoments.lean"
fi

if [[ $mode == k15 || $mode == k16 || $mode == switches || $mode == all ]]; then
    "$root/verification/switches.sh" "$lean_bin" "$build"
fi
if [[ $mode == k17 || $mode == all ]]; then
    "$root/verification/k17.sh" "$lean_bin" "$build"
fi
if [[ $mode == k15 || $mode == k16 || $mode == protected || $mode == all ]]; then
    "$root/verification/protected.sh" "$lean_bin" "$build"
fi

case "$mode" in
    all) "$root/verification/placements.sh" "$lean_bin" "$build" combined ;;
    k15|k16)
        "$root/verification/placements.sh" "$lean_bin" "$build" paired
        "$root/verification/placements.sh" "$lean_bin" "$build" six
        "$root/verification/placements.sh" "$lean_bin" "$build" eight ;;
    paired|six|eight|k19) "$root/verification/placements.sh" "$lean_bin" "$build" "$mode" ;;
esac
