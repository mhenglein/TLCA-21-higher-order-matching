#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p work
run_dir=$(mktemp -d "$PWD/work/examples-XXXXXX")
trap 'rm -rf "$run_dir"' EXIT
export TMPDIR="$run_dir"
export LEAN_PATH="$run_dir"
cd formal
for module in Syntax Semantics Normal Generate Support Search Retraction Examples FiniteModel Tables Saturation Decide Rank Stress Interpolation Binders Visibility Prune Layer Weight Rigid Dependence Observe Coordinates Positions Thin Width Refold Expense Fourth Positive Probes Spines Forced Counting Levels PathCost Reuse Sharp Live Moves Trim Compact LiveDecision Whole Two AtomPath SortCut Mixed Cycle Minimal Boundary Alternating Tight Depend ForcedWidth Recall Family Ask Access AccessView Profiles Requests Rebuild Plans DemandDecision Fan Dispatch Reentry AllTests DemandExamples Focus Watch Absorb Contract Simplify RepeatExamples DependentCall TwoCalls Branches Classify Visits Outputs Assign Remove Decode Select Residual Leaf Literal BoundTarget HiddenNo DepthCases Signals Routing Mould Cells LocalCells Stretch CellTests Cellular Colors Recolor Terminal Shell CellDecision Shortcuts CellExamples Constructor Relabel Restore Project Factor Switch Probe Parameter Universal Fixing OpenFactor LastAtom Middle ProjectExamples FactorTests Tally Numbered Saving Together Histogram HeadLabels LeafTies StretchWidth Pruning Restricted Carried Charged Windows LocalDemand Endpoints Neutral Visible Unwrap ProjectionList Unseen Exposure Prefixes ExposureExamples HiddenBodies Varying Sections Shared SharedTest SharedExamples PathWords PathRelation TypeMaps Reduction PathFactor SmallCarrier PathCases TargetAlphabet TargetTypes PathLimits OneTarget Blanks OutputCut Plateau FrontierWidth FrontierRecall Delayed Stalled PartialTarget Separation AllContexts ProbeWidth InnerTest GroundSite GroundBranch GroundDecision DelayedDecision DelayedZero RepeatedFeed FeedCheck FeedCases
do
    lean -DwarningAsError=true -o "$run_dir/$module.olean" "$module.lean"
done
lean ../scripts/Smoke.lean > "$run_dir/output"
diff -u ../scripts/smoke.expected "$run_dir/output"
cat "$run_dir/output"
