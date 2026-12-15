#!/usr/bin/env python3
"""Build standalone Lean sources, check the exact axiom inventory and replay the kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import lean_build

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "formal"
PIN = "leanprover/lean4:v4.36.0"
REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MODULES = ("Syntax Semantics Normal Generate Support Search Retraction Examples "
           "FiniteModel Tables Saturation Decide Rank Stress Interpolation Binders "
           "Visibility Prune Layer Weight Rigid "
           "Dependence Observe Coordinates Positions Thin Width Refold Expense Fourth Obstruction "
           "Positive Probes InterpolationBound Uniform Spines Forced Counting Levels "
           "PathCost Reuse Sharp Live Moves Trim Compact LiveDecision Whole Two "
           "AtomPath SortCut Mixed Cycle Minimal Boundary Alternating Tight "
           "Depend ForcedWidth Recall Family "
           "Ask Access AccessView Profiles Requests Rebuild Plans DemandDecision Fan "
           "Dispatch Reentry AllTests DemandExamples "
           "Focus Watch Absorb Contract Simplify RepeatExamples DependentCall TwoCalls Branches Classify "
           "Visits Outputs Assign Remove Decode Select Residual Leaf Literal BoundTarget HiddenNo DepthCases "
           "Signals Routing Mould Cells LocalCells Stretch CellTests Cellular "
           "Colors Recolor Terminal Shell CellDecision Shortcuts CellExamples Constructor "
           "Relabel Restore Project Factor Switch Probe Parameter Universal "
           "Fixing OpenFactor LastAtom Middle ProjectExamples FactorTests "
           "Tally Numbered Saving Together Histogram HeadLabels LeafTies "
           "StretchWidth Pruning Restricted Carried Charged Windows LocalDemand Endpoints "
           "Neutral Visible Unwrap ProjectionList Unseen Exposure Prefixes "
           "ExposureExamples HiddenBodies Varying Sections Shared SharedTest SharedExamples "
           "PathWords PathRelation TypeMaps Reduction PathFactor SmallCarrier PathCases "
           "TargetAlphabet TargetTypes PathLimits OneTarget "
           "Blanks OutputCut Plateau FrontierWidth FrontierRecall Delayed Stalled "
           "PartialTarget Separation AllContexts ProbeWidth InnerTest "
           "GroundSite GroundBranch GroundDecision DelayedDecision DelayedZero "
           "RepeatedFeed FeedCheck FeedCases "
           "Permissions CallSupport CallBound CallTags CallChecks PieceTests "
           "RowMerge StirlingBoundTables StirlingBoundCalls StirlingBoundCount StirlingBoundSizes "
           "StirlingBoundTerms StirlingBoundWitness StirlingBoundSyntax StirlingBoundEnvironments "
           "StirlingBoundLower StirlingBoundArithmetic StirlingBoundBeta StirlingBoundParameters "
           "StirlingBoundGame StirlingBoundTermination StirlingBound "
           "RowKripke RowOrder ColumnTest RowTransfer OneWorld Packing LimitTest "
           "Directed Samples SampleMaps SampleFold Ceiling "
           "CallDemand CallObstruction CallReplies CallCount "
           "CallSource CallLimit CallInputs CallChild CallExpand CallRecover "
           "CallInduction CallUniform CallEscape CallPair "
           "BlockSpace BlockRelation BlockBound BlockContext BlockTests BlockBind "
           "BlockRecover BlockEscape BlockPacket BlockCount BlockCore BlockSlice BlockGrowth "
           "CallCode CallTransmit CallFocus CallHead CallRoute CallSwitch CallRepeat "
           "Star StarDrive StarUnary StarTest StarImage "
           "RootBit RootOrder RootContext RootLoss RootPower RootStable RootPart "
           "Fork ForkTransport ForkLoss ForkProjection ForkCombine ForkEscape "
           "NeutralControl NeutralDelete NeutralChoice NeutralLink "
           "NeutralTree NeutralProduct NeutralRows NeutralUpper NeutralExact "
           "Meet MeetNumeral MeetBox MeetGrid MeetBind MeetRestore MeetConjunction MeetLimits "
           "OrderWord OrderWordBlocks OrderWordTests OrderWordForced OrderWordCapacity "
           "OrderWordWidth OrderWordDouble OrderWordReset OrderWordSingle OrderWordFamily "
           "OrderWordDrop OrderWordPack "
           "Group GroupExpr GroupBind GroupTest GroupLift GroupLocal GroupMany "
           "GroupExtend GroupApply GroupTerms GroupCover GroupLeaf GroupAll "
           "GroupSolve GroupResidual GroupRepeat GroupReject "
           "RouteSpine RouteBoard RouteSignal RouteHead RouteShared RouteGap "
           "RouteStable RouteResidual "
           "MaskWord MaskWordCount MaskWordCheck MaskWordRows "
           "MaskWordCut MaskWordPad MaskWordOpen MaskWordLower "
           "MaskWordSpine MaskWordStrip MaskWordBody MaskWordBlocks "
           "MaskWordTrace MaskWordGuard MaskWordLists MaskWordReject "
           "MaskWordName MaskWordSupply MaskWordGrid "
           "ProfileBasis ProfilePair ProfileOrder ProfileCopies ProfileSingle "
           "ProfileSupport ProfileMask ProfileRelay ProfileCode ProfileModes "
           "ProfileSelect ProfileCompress ProfilePrune ProfileHead ProfileCost "
           "ProfileBound ProfileSolve ProfileExamples "
           "RelayInk RelayDraw RelayReal RelayBridge RelayMonotone RelayRepaint "
           "RelayRoot RelayGrowth RelayStep RelayOpen RelayBounds RelayTree "
           "RelayApply RelayCount RelaySeparate RelayExpand RelayLink RelayStrategy "
           "RelayBudget RelayMasks RelaySafe RelaySplit RelaySwitch RelayFull "
           "RelayProtect RelayChange RelayPositive RelayMeasure RelayTerms RelayCost "
           "RelayDecision RelayExamples "
           "ChoiceRows ChoiceParts ChoiceFocus ChoiceMaps ChoiceSplit ChoiceExpose "
           "ChoiceStatic ChoiceTemplate ChoiceHoles ChoiceReduce ChoiceList "
           "ChoiceBuild ChoiceAssemble ChoiceApply ChoiceFamily ChoiceSignals "
           "ChoiceMarkers ChoicePair ChoiceForce ChoiceSingle ChoiceGates ChoiceLimit "
           "TraceCutBase TraceCutWord TraceCutFirst TraceCutSites TraceCutGate "
           "TraceCutPick TraceCutWidth TraceCutPaste TraceCutCore TraceCutOrder "
           "TraceCutBound TraceCutProbe TraceCutSuite TraceCutDecision "
           "TraceCutReentry TraceCutSingle TraceCutCell TraceCutMix TraceCutConverse "
           "TraceCutFactor TraceCutColours TraceCutChange TraceCutDiagonal "
           "TraceCutCompose TraceCutIsolate TraceCutGroup "
           "CompleteHeadCost CompleteHeadReady CompleteHeadStep "
           "CompleteHeadNormalize CompleteHeadPlan CompleteHeadEdit CompleteHeadRate "
           "CompleteHeadLeast CompleteHeadPoint CompleteHeadSafe CompleteHeadRole "
           "CompleteHeadHoles CompleteHeadImage CompleteHeadProject "
           "CompleteHeadCheck CompleteHeadScan CompleteHeadInfer CompleteHeadWeight "
           "CompleteHeadBound CompleteHeadDecision CompleteHeadExamples "
           "CallbackTree CallbackScore CallbackFit CallbackTie CallbackPoint "
           "CallbackNatural CallbackSupply CallbackReal CallbackValue "
           "CallbackSubstitute CallbackProbe CallbackProper CallbackChanges "
           "CallbackFamily CallbackLift CallbackReset CallbackApply CallbackDetect "
           "CallbackCold CallbackStatic CallbackUnary CallbackWash CallbackChain "
           "CallbackLive CallbackSum CallbackCompress CallbackCopies CallbackPivot "
           "CallbackPattern CallbackPrefix CallbackSupplies CallbackInspect "
           "CallbackFinite CallbackVisit CallbackGate CallbackGreedy CallbackBalance "
           "CallbackSpend CallbackSwitch CallbackSyntax CallbackSpine CallbackClass "
           "CallbackSplice "
           "CallbackBind CallbackCurry CallbackProgram CallbackBranch CallbackCode "
           "CallbackSumRate CallbackRates CallbackPart CallbackSafe CallbackPrice "
           "CallbackVector CallbackRowTerm CallbackChoice CallbackPaid "
           "CallbackEntries CallbackFixed CallbackRigid CallbackSequence "
           "CallbackPath CallbackSmall CallbackDraw CallbackFold CallbackInk "
           "CallbackCut CallbackSlots CallbackSums CallbackTerm CallbackShrink "
           "CallbackBudget CallbackWidth CallbackBound CallbackDecide "
           "CallbackExamples "
           "TwinWord TwinRel TwinMatch TwinPower TwinMix TwinTest TwinProduct "
           "TwinForce TwinInput TwinTyped TwinTrials TwinLong TwinGroup TwinScan "
           "TwinObstruction TwinRebuild TwinTwo "
           "StretchTrial StretchSpan StretchRegular StretchPath StretchFormal "
           "StretchCost StretchSample StretchCover StretchObserve StretchLocal "
           "StretchRates StretchTop StretchWalk StretchSegments StretchPlan "
           "StretchEdit StretchDiscount StretchSplit StretchCheaper StretchBare "
           "StretchCompatible StretchControl StretchMinimum StretchShorten "
           "StretchVector StretchVectorSafe StretchCompare StretchGate StretchAlter "
           "StretchSpine StretchSyntax StretchBack StretchRecipe StretchCopies "
           "StretchShift StretchSpread StretchSpreadFit StretchPlug StretchCone "
           "StretchThin StretchMasks StretchSetup StretchSupply StretchPanel "
           "StretchReplace StretchAdd StretchTypes StretchAvailable StretchCompress "
           "StretchProbe StretchBudget StretchWidthBound StretchDecide "
           "StretchExamples "
           "VisitHeads VisitPlug VisitSite VisitPath VisitBoard VisitReduce "
           "VisitSpine VisitPad VisitPacket VisitDepth VisitMinimum VisitSlots "
           "VisitActual VisitBest VisitKeep VisitLocal VisitValid VisitChild "
           "VisitRoute VisitCeiling VisitRestart VisitOrdered VisitBudget VisitWidth "
           "VisitSimple VisitBasic VisitRecall VisitLinear VisitTwins VisitFork "
           "TwinLane TwinPair TwinTrack TwinTriple TwinRead TwinProbe TwinAccess "
           "TwinPost TwinThreshold TwinClean TwinWindow TwinEarly TwinFactor "
           "TwinCapture TwinLocate TwinNeed TwinInstances "
           "SideCompare SidePure SideTypes SideNames SideSpare SideShrink SideBatch "
           "SideTrace SideShape SideAlter SideSelect SideCarry SideRoot SideLift "
           "SideSlot SideClass SidePath SideRankSplit SideRank SideWalk SideCharge "
           "SideLeast SideLocal SidePhase SideGround SidePass SideRoute SideBound "
           "SideBudget SideDecision SideExamples SidePair SideUniform SideScale "
           "SideWhole SideSuite "
           "RepeatHeadSwitch RepeatHeadRead RepeatHeadBuilt RepeatHeadGuard "
           "RepeatHeadCount RepeatHeadTable RepeatHeadPatch RepeatHeadUnder "
           "RepeatHeadAgain RepeatHeadTree RepeatHead RepeatHeadTuple "
           "RepeatHeadProblem RepeatHeadTwinSite RepeatHeadTwinNames "
           "RepeatHeadTwinStrict RepeatHeadTwinWipe RepeatHeadTwinChoice "
           "RepeatHeadTwinLambda RepeatHeadTwinPulse RepeatHeadTwinProof "
           "RepeatHeadTwinGaps RepeatHeadTwinBlock RepeatHeadTwinPath RepeatHeadTwin "
           "RepeatHeadExamples RepeatHeadChecks "
           "SelectorUseSupport SelectorUseRead SelectorUseSafe SelectorUseMore "
           "SelectorUseFull SelectorUseGround SelectorUsePick SelectorUseLeaf "
           "SelectorUseSeen SelectorUseSet SelectorUseLedger SelectorUseCase "
           "SelectorUseMove SelectorUseRoot SelectorUseApply SelectorUseCounter "
           "SelectorUsePlan SelectorUseCut SelectorUseVariable SelectorUseCompose "
           "SelectorUseTree SelectorUseBundle SelectorUseWhole SelectorUseTests "
           "SelectorUseExamples SelectorUseWord SelectorUseRecall SelectorUseDepth "
           "LoftSlots LoftSmallSub LoftSmall LoftEraseProtected LoftErase LoftPath "
           "LoftRankTypes LoftRankScope LoftRankLane LoftRankSplit LoftRankLocal "
           "LoftRankSchedule LoftRankBound LoftRankGuard LoftRankWhole "
           "LoftRankDecision LoftClear LoftShade LoftBelow LoftTerm LoftVoid "
           "LoftAligned LoftFirst LoftTested LoftSub LoftRounds LoftRoundTrip "
           "LoftRetract LoftProxy LoftPlug LoftChain LoftPasses LoftProtect "
           "LoftRelate LoftFinish LoftName LoftBoard LoftSupport LoftPlan LoftAlong "
           "LoftCap LoftDecision LoftSuite LoftExamples LoftPair LoftLimit LoftRange "
           "SegmentGates SegmentAnd SegmentStack SegmentMask SegmentSites "
           "SegmentActive SegmentWide ScanJoin").split()
CORE = {"propext", "Quot.sound", "Classical.choice"}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def run(args, env, cwd):
    p = subprocess.run(args, cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(p.returncode == 0, f"{args[0]} failed ({p.returncode})\n{p.stdout}")
    return p.stdout.strip()


def declarations():
    require(set(p.stem for p in SRC.glob("*.lean")) == set(MODULES),
            "unexpected or missing Lean modules")
    names = []
    seen = {"Init"}
    for mod in MODULES:
        ns = []
        s = (SRC / (mod + ".lean")).read_text()
        require(not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|"
                              r"implemented_by|extern|opaque|partial|run_tac)\b",
                              re.sub(r"/-.*?-/", "", s, flags=re.S)),
                "unaudited declaration or tactic in " + mod)
        for line in s.splitlines():
            if line.startswith("import "):
                require(line.split()[1] in seen, "unverified dependency: " + line)
            elif line.startswith("namespace "):
                ns.append(line.split()[1])
            elif line.startswith("end "):
                require(ns.pop() == line.split()[1], "namespace mismatch")
            elif line.startswith("theorem "):
                names.append(".".join(ns + [line.split()[1]]))
        require(not ns, "open namespace in " + mod)
        seen.add(mod)
    require(names and len(names) == len(set(names)), "empty or duplicate audit")
    return names


def inspect(lean, env, folder):
    names = declarations()
    audit = folder / "Audit.lean"
    audit.write_text("".join("import " + m + "\n" for m in MODULES)
                     + "".join("#print axioms " + n + "\n" for n in names))
    out = run([lean, "-DwarningAsError=true", audit.name], env, folder)
    found = {}
    for name, ax in re.findall(r"'([^']+)' (?:does not depend on any axioms|"
                               r"depends on axioms: \[([^\]]*)\])", out):
        actual = sorted(x.strip() for x in ax.split(",") if x.strip())
        require(set(actual) <= CORE, f"unexpected axioms: {name}: {actual}")
        require(name not in found, "duplicate axiom line: " + name)
        found[name] = actual
    require(set(found) == set(names), "incomplete audit: " + str(set(names) ^ set(found)))
    return found


def digest():
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(SRC.glob("*.lean"))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    lean_build.options(parser)
    args = parser.parse_args()
    lean = shutil.which("lean")
    require(lean, "Lean 4.36.0 required")
    for folder in (ROOT, SRC):
        require((folder / "lean-toolchain").read_text().strip() == PIN, "toolchain pin mismatch")
    expected = json.loads((SRC / "axioms.json").read_text())
    names = declarations()
    require(set(names) == set(expected), "inventory does not match source")
    initial = digest()
    (ROOT / "work").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="replay-", dir=ROOT / "work") as d:
        folder = Path(d)
        env = dict(os.environ, LEAN_PATH=d, TMPDIR=d)
        env.pop("LEAN_SYSROOT", None)
        version = run([lean, "--version"], env, SRC)
        require("version 4.36.0," in version and REV in version, "wrong Lean: " + version)
        checker = Path(run([lean, "--print-prefix"], env, SRC)) / "bin" / "leanchecker"
        print(version, flush=True)
        paths = {m: SRC / (m + ".lean") for m in MODULES}
        lean_build.compile_all(paths, folder, checker.parent / "lean", version,
                               lambda cmd, cwd: run(cmd, env, cwd), args)
        actual = inspect(lean, env, folder)
        require(actual == expected, "axiom drift: " + str([n for n in names
                                                        if actual[n] != expected[n]]))
        print("exact axiom checks", len(actual), flush=True)
        smoke = ROOT / "scripts" / "Smoke.lean"
        observed = run([lean, "-DwarningAsError=true", smoke], env, SRC)
        require(observed == (ROOT / "scripts" / "smoke.expected").read_text().strip(),
                "smoke mismatch: " + observed)
        print("executable examples", observed, sep="\n", flush=True)
        if args.edit:
            require(initial == digest(), "source changed during build")
            print("Edit check passed. Fresh replay and report skipped.")
            return
        imports = folder / "Replay.lean"
        imports.write_text("".join("import " + m + "\n" for m in MODULES))
        run([lean, "-DwarningAsError=true", "-o", "Replay.olean", imports.name], env, folder)
        replay = run([checker, "--fresh", "-v", "Replay"], env, folder)
        require(replay == "replaying Replay with --fresh", "unexpected replay: " + replay)
        require(initial == digest(), "source changed during replay")
        print(replay, flush=True)
    report = {"compiler": version, "modules": MODULES, "source_sha256": initial,
              "exact_theorem_checks": len(names), "kernel": replay,
              "smoke": observed.splitlines(), "checks": "PASS", "scope": "Only the declarations in the listed modules"}
    (ROOT / "results").mkdir(exist_ok=True)
    (ROOT / "results" / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print("PASS")


if __name__ == "__main__":
    main()
