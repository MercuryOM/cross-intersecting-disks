# Verification record

Local run on 26 December 2026. See [REPRODUCE.md](REPRODUCE.md) for commands and [comparison.md](comparison.md) for mathematical scope. The stages were run on one Windows x86-64 installation, with some checks overlapping.

## Build and statement

* Python 3.13.7, Git 2.51.0.windows.1, [Lean 4.38.0-rc1](lean/lean-toolchain) commit `4b0b4e960f459d46bcc702df65fcda065cba602f`, lean4export 3.2.0. Mathlib HEAD was `c27054354a5b5b5c99b64672e14ffaab7d8ba28b`. All nine Git HEADs matched [the pins](lean/dependencies.json). The [tool inventory](evidence/tools.json) gives executable digests for this machine, separate from the source lock.
* [Build log](evidence/build.log). A separate copy supplied the inputs. The initially empty build directory received no project object files or pregenerated proof modules. Seventeen generated sources matched their reference bytes. All 46 project modules plus two specification and bridge modules compiled without warnings using five build workers. [Natural](evidence/Natural.log), [Complete](evidence/Complete.log), [Lower](evidence/Lower.log) and [Independent](evidence/Independent.log) show the printed types or axiom reports.
* The comparison-only [Challenge](audit/Challenge.lean) was compiled separately after exporting the solutions. [Export log](evidence/export.log) and [SHA-256 values](evidence/exports.json) distinguish the three files. Their hashes matched the preceding local audit. The challenge declares three obligations. These declarations are absent as axioms from both solutions.

| Export | Roots | Bytes |
|---|---|---:|
| `original.ndjson` | `G.Lower.sharp`, `G.colorful_disks`, `G.exactFour`, `G.upper`, `G.witness`, `G.witness_exact` | 193,047,823 |
| `full.ndjson` | Those six plus `AuditG.exactSites`, `AuditG.solution`, `AuditG.tight`, `AuditG.both` | 193,271,444 |
| `challenge.ndjson` | `AuditG.solution`, `AuditG.tight`, `AuditG.both` as obligations | 84,174,012 |

## What the roots actually use

[Graph summary](evidence/closure.log) · [Local declarations and local edges](evidence/full.local.tsv) · [Root statistics](evidence/full.roots.tsv) · [Integrity check](evidence/integrity.log)

The original export is a byte prefix of the extended export. All 32,198 expanded declarations and 647,612 direct edges of the original graph are retained, with 39 more declarations in the extended graph. The extended export has 32,237 expanded declarations and 648,402 direct edges. Of these declarations, 31,601 are reachable from the ten roots together. The other 636 are recursors exported with inductive blocks. The 30,582 records reported by the external programs count such blocks differently.

The environments loaded 5,487 and 5,489 modules respectively. The probe checked module paths against the selected toolchain, package libraries and fresh project. It matched declaration names, kinds and direct dependency sets against the loaded environment and attributed declarations to modules. This comparison alone does not test every character of every proof term. The export replay is separate.

Each of the ten roots reaches exactly `propext`, `Classical.choice` and `Quot.sound` as axioms. The upper bound reaches all 258 layout theorems and no declaration in `G.Lower`. The lower roots `G.Lower.sharp` and `G.witness` do not reach `G.upper`. [rows.tsv](evidence/rows.tsv) records all 77 direct rows and 240 face leaves, including the 121 distinct short bounds used across 59 exclusions.

Two source lemmas, `G.axis` and `G.pair`, compile but are outside the solution exports. The generated equality lemma `G.vec.eq_1` appears in two modules with equal type, proof and full record. The compiler-generated partial helper `G.Poly.clip._unsafe_rec` is absent from the exported proofs. The used definition `G.Poly.clip` is safe.

## Replay and controls

| Check | Input | Exit | Seconds | Evidence |
|---|---|---:|---:|---|
| leanchecker | Original | 0 | 664.69 | [accepted](evidence/original.leanchecker.log) |
| leanchecker-paranoid | Original | 0 | 813.99 | [accepted](evidence/original.leanchecker-paranoid.log) |
| con-ron, verified | Challenge and full solution | 0 | 169.59 | [three targets justified](evidence/compare.con-ron.log) |
| con-leche, verified | Challenge and full solution | 0 | 264.85 | [three targets justified](evidence/compare.con-leche.log) |
| con-ron, verified negative control | False three-point target, same solution | 1 | 127.18 | [expected type rejection](evidence/wrong.compare.log) |

[Kernel run](evidence/kernel.log) · [Comparison run](evidence/compare.log) · [Negative run](evidence/negative.log)

Both leanchecker executables report acceptance by Lean's default kernel. The paranoid build belongs to that same implementation family. Con-ron is a Rust port of con-leche. The evidence thus has two main implementation lineages with a shared export format. The comparison's “3 axioms justified” refers to the three challenge obligations. The negative control changes the target upper bound while keeping the names. Rejection specifically cites `AuditG.solution` and `AuditG.Upper`.

The five original finite checks were repeated from a copy with matching output. [Four-dimensional enumeration](evidence/poly4.log) and [arrangement and weight check](evidence/arrangement.log) add independent arithmetic checks on the same data. The [geometric controls](logs/controls.txt) concern incomplete shortcuts. Neither is a counterexample to the theorem.

## Limits

The flat package layout, compiler and cached dependency libraries were reused. Lean and Mathlib were not rebuilt from source, and cached objects were not traced back to clean builds of their Git trees. Dependency installation, the nested Mathlib layout, other operating systems and an independent machine remain untested here. Executable hashes identify files without certifying their provenance. Mathematical interpretation, the exposition, historical references, external link availability, originality and publication suitability require separate review.
