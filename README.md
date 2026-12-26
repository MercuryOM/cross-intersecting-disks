# Four points suffice for one colour of cross-intersecting disks

**MercuryOM · Research manuscript · Computer-assisted proof · 26 December 2026**

Let R and B be two finite families of closed disks in the Euclidean plane. Suppose every red disk intersects every blue disk. Then **one entire family can be hit by a single set of at most four points**. Four is best possible. Radii may vary, and disks of the same colour need not intersect.

This addresses [Conjecture 7.1, p. 17](https://d-nb.info/134232336X/34#page=17) in [*Transversals to Colorful Intersecting Convex Sets* by Gomez-Navarro and Roldán-Pensado](https://doi.org/10.1007/s00454-024-00669-3). We interpret “circles” as filled closed disks, consistent with the convex-body setting of Theorem 1.2 and Section 4. Boundary circles alone are outside the claim.

## Proof and scope

* [Upper bound, in Chinese](proof.zh.md). A common stereographic normalization produces a pair of supporting caps of one colour. In the difficult parameter range, try four sites for red. If a red cap is missed, every blue cap must intersect that same missed cap. This extra constraint yields a common four-site layout for blue.
* [Certificate guide, in Chinese](certificates.zh.md). Two implementations check the finite inequalities using integer and rational arithmetic. The normalization, support argument, parameter reduction and change of colour require mathematical review.
* [Sharpness, in Chinese](lower.zh.md). Copying a classical pairwise-intersecting example into both colours gives the lower bound. We also supply a [19-disk integer example](lower.txt) whose three-point coverage is at most 18 disks. No minimality of the example is claimed.

This is an AI-assisted research draft. AI tools were used extensively in developing the arguments, writing the programs and checking the proof. The manuscript has not undergone external peer review. A separate Lean 4 formalization is in progress. This version contains no claim of a completed formal verification.

## Reproduce locally

Run from the repository root with standard Python 3.13 and assertions enabled. No downloads or third-party packages are needed.

~~~sh
python -B verify_four.py
python -B cross_check.py
python -B controls.py
python -B lower_weights.py
python -B lower.py
~~~

| Check | Expected result |
| --- | --- |
| [Main verifier](logs/verify_four.txt) | 154 direct systems and 1,412 face systems pass. Of 240 face boxes, 59 are excluded and 181 have layouts. |
| [Second verifier](logs/cross_check.txt) | 154 and 1,448 systems pass. The latter count keeps repeated corners. |
| [Negative controls](logs/controls.txt) | Both deliberately weakened arguments fail as expected. |
| [Weighted exclusions](logs/weights.txt) | 402 exclusions. The script regenerates [weights.tsv](logs/weights.tsv). |
| [Intersection enumeration](logs/lower.txt) | 171 intersecting pairs, 4,060 triples of maximal masks, at most 18 disks hit. |

For verification start with the theorem and the geometric reductions in the manuscript. A successful run establishes the finite checks only.
