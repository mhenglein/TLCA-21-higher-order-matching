# Evidence for the three-slot construction

22 December 2026 · [Proof and scope](README.md) · [Larger alphabets](higher.md) · [Issue #9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9)

## What is proved

The lower bounds compare the constructed lists with **all** successful answers in the stated uniform-prefix problem. The passage to one common word is mathematical. It rests on the opening, pin, width, hoisting and simultaneous-use lemmas of the [draft at 58bf793](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/58bf79398b447577e57af09604aa008056090e64/experiments/closed_children_overnight/j_five/order-five-j.tex). The proof gives an explicit answer of the same length for each list. No assertion of a sharp maximum over lists follows.

| Construction | Minimum for its own list | Principal evidence |
| --- | ---: | --- |
| Earlier three-exit list | 8,806 | Draft (IC2), before the change of current mates |
| Modified three exits | 11,353 | Section 7, with the original IC argument on unchanged cuts |
| Adaptive order before final switches | 15,548 | Sections 2–5, including the independent simultaneous word |
| Same construction with final switches | 15,559 | Section 6, including the separate proof of eleven surviving positions |

One review traced the arbitrary-answer argument through the guard comparisons and the two physical orders, including replays with different intermediate states. A separate review started from the interval constraints and checked the exact word lengths and realization. The former also checked the change to the original IC proof and the higher-arity transfer. These are reviews of the stated uses of the draft, with the draft lemmas as dependencies. They do not constitute a new verification of that entire manuscript.

## Points corrected or made explicit

* At a bit, both choices must fit one word. A fresh test requires the same written occurrence across its two continuations. A successful arbitrary answer need not read the proposed bits in order. Compare only through the next prescribed first or the earlier designated target. The exchange of histories uses the first place the two executions can differ.
* For a history already containing L, appending L increases eligibility by the larger of one and the number of trailing skips. In particular a single trailing R does give a new bit. All six relevant four-singleton cases with four available bits end in LRR. A stand-alone triple and a triple inside a four-name half can number their three pivots differently. Both choices are onto.
* With final switches, order the surviving uses by the pin of each protect row. Restarting a guarding exposure or an ancestor loses the pin. The comparison after the last switch stays inside its body until the return. The special last field on the earlier protect rows is used to establish the remaining free occurrences. The two-letter test proposed in an early review cannot establish whether removing this field lowers the cost. No such necessity claim is made.
* At a nonempty cut the exit-0 bit already present in (OR5) is counted once. At the other exits one must distinguish the reserved mate and the earlier skipped first. In the skipped case the retained order row and the boundary row of the history selecting that first give the two strict inequalities by transitivity.
* For four slots, the normalized partial sum through depth 16 is only 216.810396194458… . Even depth 23 falls short of 216.8169. Through depth 24 the excess is exactly 33749/41943040000 before the much smaller correction for failed histories. The higher-arity argument uses the short encoder and the common-interval result. It does not import the numerical rule or the eleven switches from three slots.

## Finite checks

The replay used Python 3.12.5 with assertions enabled and Apple clang 17.0.0 in C++17 mode. Run from this directory. The programs read the sibling draft scripts in the same checkout. No network, stored search output or seed is required. The four-slot and packed tests are the slower checks.

```sh
set -e
set -o pipefail
unset TLCA_DRAFT
export PYTHONDONTWRITEBYTECODE=1
python3.12 -B independent/audit.py
python3.12 -B independent/rounds.py
python3.12 -B independent/higher_audit.py
python3.12 -B typed.py
python3.12 -B edges.py
python3.12 -B higher.py
python3.12 -B full_term.py
python3.12 -B groupzero.py
python3.12 -B three_slot.py --all --typed
python3.12 -B four_check.py
work=$(mktemp -d)
TMPDIR="$work" c++ -fno-modules -std=c++17 -O3 -Wall -Wextra packed_beta.cc -o "$work/packed_beta"
python3.12 -B write_terms.py | "$work/packed_beta"
python3.12 -B four_names.py | "$work/packed_beta"
```

All commands above passed. The Python and C++ programs exchange native 32-bit unsigned integers. Use an environment in which Python's unsigned int and the C++ type have that size. The checks rely on assertions in both languages.

* [Small typed counterexamples](typed.py) preserve all 74 old successes at cost 17 on two names. Closed normalization gives different terms on the two additional requests in Section 1. [Two edge checks](edges.py) distinguish the opposite from the current direction in the T chain, and erasing a bit test from erasing just its children. The order witness guards at 27, passes 40 and returns at 27.
* [The three-exit change](groupzero.py) gives 156 typed successes at the forced small cut. At six names all 128,601 distinct decoded requests hit at their assigned sources and all 80,633 individual reversals failed as expected. At four names the new cost 384 first differs from the old 348. The original small Python evaluator exceeded its two-million-step limit on this extra test. [The full four-name serializer](four_names.py) instead supplied the 3,975 distinct typed requests to the generic machine. All passed, with a maximum of 3,334,167 machine steps.
* [The larger program](three_slot.py) has 65,193 first-test nodes, 8,630 bit nodes and 73,824 leaves at six names. The 358,930 generated rows give 357,875 distinct specifications. Repeated specifications have identical expected source and comparisons. Every distinct row hit at the expected source after the (BC4) conversion. All 145,079 individual order reversals lost. The longest positive run used 49,790 of 1,000,000 permitted steps. Closed normalization and a second evaluator also checked 14, 89 and 752 rows at one, two and three names respectively, with costs 4, 19 and 101. Open recovery was tested at every assigned code for one through six names.
* [Independent reconstruction](independent/audit.py) and [rounds](independent/rounds.py) recompute the raw counts and check the common word of length 15,548. The four contributions below the first two turns are 4,130, 3,737, 3,941 and 3,737, plus three positions above them. SHA-256 of the independent word is `e8ab4550aeec8a807bd9d5449f6595db2716979e0e8dc8a12e64fc0fd3cbfc24`.
* [The separately built packed answer](full_term.py) has 979,368 ground nodes. A traversal checks closure, long β-normal form, arities and Y-depth 15,559. [The serializer](write_terms.py) and [generic β evaluator](packed_beta.cc) run the actual term without decoding into blocks or access to expected hit sources. All 34 positive samples passed, including every switch row, both four-name variants, a skipped bit, an early return and the all-L late case. A negative control failed as expected. The late case took 2,231,145,501 machine steps. An earlier uncompressed trial exhausted 800 million steps and a retry exited with status 137. The successful machine compacts live environments and stops at five billion steps per case. The Python machine separately checked the root, all switch rows and the failing control.
* [Four slots](four_check.py) checks that the six short questions distinguish all 288 codes and that every code recovers the intended open name. The small programs with one, two and three names passed closed typed tests on 14, 89 and 752 rows with the four-slot encoder. These small programs test the transfer. They do not instantiate the entire 288-name construction. [The integer calculation](higher.py) and [independent audit](independent/higher_audit.py) check the larger-alphabet arithmetic.

For the replay, SHA-256 values of the standard output from the six-name program, three-exit program and 35-case packed run respectively were

```text
6ae7ccfc72df163577a8752e79ec08f6efd3009870160c012e6288d50c5a3282
ae23edf60d0a74cbd19eae036767b01f9ed248cf1fac9275e383dcf7a9d6e900
e72e33c24008a49efde3da87c030d67e4ecff3305fdfe8037ce7992d30543c7c
```

## Lean boundary and open tests

[Exact external Lean inputs and results](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7932697198) use Lean 4.33.1 and `native_decide`. They check the finite eligibility recurrence, word certificates and four-slot arithmetic. The reduction of arbitrary answers and the general lower bounds remain ordinary mathematics.

Closed evaluation of all 357,875 full packed six-name instances was not run. Only the decoded check covers every one of them. The earlier attempt to find a shortest universal word for all adaptive orders on three full pairs ended without an answer. Neither test is used to infer a negative result. The next question is how much sharing an arbitrary list forces across the possible first tests. An upper bound for this construction alone would leave the unrestricted maximum open.
