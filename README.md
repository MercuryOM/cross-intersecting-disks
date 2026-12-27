# Four points pierce one colour of cross-intersecting disks

**MercuryOM · v2.0 · Lean 4 proof**

For finite red and blue families of closed planar disks with every red disk meeting every blue disk, at most **four points** suffice to hit all disks of one colour. Four is sharp. The new proof includes a 19-disk lower example and a revised upper certificate. See Natural.lean.

## Formal verification

[Proof directory](Lean-v2.0/) · 101 Lean files. The Lean sources match the audited snapshot byte for byte. The Windows build helper defaults to a local package directory. For replay use Windows, elan with the pinned toolchain, Python 3 with assertions enabled, and PowerShell from this directory:

    cd Lean-v2.0
    lake update
    lake exe cache get
    $env:G_PACKAGES = (Resolve-Path .lake/packages).Path
    python -X utf8 -B audit.py

The project audit rebuilt local modules against cached mathlib, examined theorem statements and axiom dependencies, and replayed exports with leanchecker, con-leche and con-ron. Only the standard axioms propext, Classical.choice and Quot.sound were allowed. The bundled driver does not necessarily run every independent check. The audit does not establish novelty or constitute peer review.

AI systems assisted research, proof writing, implementation and checking. Gemini contributed to earlier lemmas. In the simplified proof, tool restrictions for six delegated tasks were not enforced. No tool use was observed there and the relevant lemmas were rewritten independently. Original work © MercuryOM. All rights reserved. Third-party dependencies retain their own terms.

---

## Historical notes for the previous release

The status, scripts and checksums described below refer to the earlier version only.

Four points suffice for one colour of cross-intersecting disks

**MercuryOM** · Research manuscript, Lean 4 proof and exact certificates · 26 December 2026

If every red disk meets every blue disk in two finite families of **closed Euclidean disks**, one set of at most four points hits every disk of one colour. **Four is best possible.** Radii may vary. Empty families, repetitions, singletons, containment and tangency are allowed. Same-colour disks may be disjoint.

This addresses the filled-disk reading of [Conjecture 7.1, p. 17](https://d-nb.info/134232336X/34#page=17) of Gomez-Navarro and Roldán-Pensado, [*Transversals to Colorful Intersecting Convex Sets*](https://doi.org/10.1007/s00454-024-00669-3). The conjecture uses “circles” in connection with the convex-body setting and Danzer's theorem. The opening of the manuscript gives a counterexample for boundary circles.

## Where to start

| Goal | Read |
|---|---|
| Check the mathematics | [English proof with the 19-disk example](proof.md) · [Direct layouts](direct.txt) · [Face layouts](faces.txt) · [Disk coordinates](lower.txt) · [Triple certificates](logs/weights.tsv) |
| Check the quantifiers | [Independent specification](lean/Statement.lean) · [Indexed theorem and witness](lean/Natural.lean) · [Proof of the specification](lean/Independent.lean) |
| Follow the formalization | [Proof comparison](comparison.md) · [Final assembly](lean/Complete.lean) · [Row-to-theorem index](evidence/rows.tsv) |
| Repeat the checks | [Reproduction instructions](REPRODUCE.md) · [Verification record](VERIFICATION.md) · [SHA-256 manifest](SHA256SUMS.txt) |
| Read the Chinese account | [上界证明](proof.zh.md) · [有限证书](certificates.zh.md) · [最优性与紧例](lower.zh.md) |

The proof puts both colours on one sphere. Two smallest caps of one colour constrain every cap of the other colour. In the difficult range, try four sites for red. If the trial fails, fix one missed red cap. Its intersection with every blue cap supplies the additional inequality that lets four new sites work for all of blue. This order of choices is essential.

## Quick check

Run from the extracted root with Python 3.11 or later and assertions enabled.

```sh
python -B -X utf8 verify.py hash
python -B -X utf8 verify.py finite ../disk-finite
python -B -X utf8 audit/index_rows.py
```

Choose a fresh output directory. These offline checks cover the finite calculations using the Python standard library. For the geometry in Lean, follow [the build and export steps](REPRODUCE.md). The package contains the complete local Lean sources, generators and audit code. The toolchain, Mathlib and large generated exports are obtained or built separately.

## Status and history

The [initial public commit](https://github.com/MercuryOM/cross-intersecting-disks/commit/bbc286dd57d42740a0d9c8022482dd0a8ff98b33) presented the Chinese manuscript, certificates and Python checks. This revision adds an English argument, a formal proof of both bounds, a separately specified target and local replay evidence. The original tables and coordinates are unchanged. The original Chinese proof's final status paragraph has been updated.

The Lean theorem and sharpness proof were rebuilt and checked locally with pinned dependencies. The formal proof makes different choices in §2.2, §5 and the lower bound. See the [comparison](comparison.md) before citing it as verification of a particular argument. AI tools were used extensively throughout the research, proof development, formalization, implementation, checking and writing. There has been no external peer review. No claim of global priority or minimality of the 19-disk example is made.
