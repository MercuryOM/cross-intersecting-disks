# Reproduce the proof

Use the root of the extracted source tree as the working directory. Paths in commands are examples relative to that root. Use Python 3.11 or later, with assertions enabled and UTF-8 mode. The local reference run used Python 3.13.7. Use fresh output directories for each new run. Keep them outside the source tree. A checksum verifies bytes against this copy's manifest. It does not authenticate the publisher.

## 1. Read and check the finite argument

No Lean installation or third-party Python packages are needed for this step. All three commands work offline.

```sh
python -B -X utf8 verify.py hash
python -B -X utf8 verify.py finite ../disk-finite
python -B -X utf8 audit/index_rows.py
```

The [driver](verify.py) creates a new working directory. It checks the original five programs against the reference output, regenerates [weights.tsv](logs/weights.tsv) there and runs two further checks. It accepts CRLF or LF for the regenerated weights. The bundled data have fixed bytes. Running `lower_weights.py` directly would overwrite its neighbouring weights file. The driver avoids that. For a smaller first check run `python -B -X utf8 verify_four.py` alone. The [index checker](audit/index_rows.py) decodes all 317 input lines and compares their boxes, rays and shared short bounds to [rows.tsv](evidence/rows.tsv) and the Lean sources.

| Calculation | Inspect | Expected |
|---|---|---|
| Upper, cotangent | [source](verify_four.py), [output](logs/verify_four.txt) | 154 direct and 1,412 face systems, 59 excluded boxes |
| Upper, tangent | [source](cross_check.py), [output](logs/cross_check.txt) | 154 and 1,448, retaining coincident corners |
| Negative controls | [source](controls.py), [output](logs/controls.txt) | Detect the gap after 51 degrees and a miss without the third intersection constraint |
| Lower, weights | [source](lower_weights.py), [output](logs/weights.txt) | 360 + 9 + 33 exclusions |
| Lower, intersections | [source](lower.py), [output](logs/lower.txt) | 171 crossing pairs, 28 maximal masks, maximum 18 hits with three points |
| Upper, four-dimensional | [source](audit/poly4.py), [output](evidence/poly4.log) | 1,602 systems, 25,386 vertices, 191,287 distinct within-system pairs |
| Lower, extrema | [source](audit/arrangement.py), [output](evidence/arrangement.log) | Same maximum, four explicit plus-sign intersections and every recorded deficit checked |

The four-dimensional program parses the integer literals in the batch sources without calling their generator. It adds the lower and upper bounds on $s$ as two more half-spaces in $(Y,s)$. A recession direction must have zero last coordinate, so the boundedness argument of [§5](proof.md) applies. It solves every independent four-row subsystem and retains feasible vertices in positive-denominator homogeneous coordinates $(Y,s,h)$. The form

$$
 B((Y,s,h),(Z,t,k))=hk+st-Y\cdot Z
$$

is strictly positive on each vertex paired with itself, and nonnegative on every distinct vertex pair in that system. Expanding the self-pairing of a convex combination gives strict positivity. The program requires zero negative mixed pairs on this input. This checks the systems, while coverage and reduction to them are separate obligations.

## 2. Prepare dependencies once

Skip installation if the exact release and a compiled, pinned Mathlib workspace are already available. The build and audit drivers do not fetch or update packages. The following optional preparation commands for a new machine **use the network**. They obtain only public dependencies. They were not run as part of this offline verification.

Use Git, elan and the [specified Lean release](https://github.com/leanprover/lean4/releases/tag/v4.38.0-rc1). The [toolchain file](lean/lean-toolchain) and [nine commit pins](lean/dependencies.json) fix the versions. Check out [Mathlib at the pinned commit](https://github.com/leanprover-community/mathlib4/tree/c27054354a5b5b5c99b64672e14ffaab7d8ba28b) including its Git metadata. Its own `lake-manifest.json` fixes the other eight dependencies. Keep that manifest. Do not advance its revisions.

```sh
elan toolchain install leanprover/lean4:v4.38.0-rc1
git clone https://github.com/leanprover-community/mathlib4.git ../disk-mathlib
git -C ../disk-mathlib checkout --detach c27054354a5b5b5c99b64672e14ffaab7d8ba28b
cd ../disk-mathlib
lake exe cache get
elan which lean
```

If no matching cache is available, build the dependency in that checkout with `lake build Mathlib` using the same pins. Return to the disk source root. The parent of the path printed by `elan which lean` **inside that pinned Mathlib checkout** is the real toolchain bin directory. In the commands below replace `../lean-bin` with that directory. The bin directory should sit next to `lib/lean` in the release tree. Do not point it at an elan proxy directory.

Two dependency layouts are supported.

* `--mathlib ../disk-mathlib` uses the Mathlib root and its own `.lake/packages` for the other eight repositories.
* `--packages ../disk-packages` uses a flat Lake package directory with all nine repositories, including one named `mathlib`. This was the locally tested layout.

For either layout the driver checks all nine Git HEADs, verifies the Lean version and commit, and uses only the selected package libraries under `.lake/build/lib/lean` in addition to the fresh project and the toolchain. Cli must have the pinned checkout but needs no compiled library here. A missing library usually means the dependency cache has not been populated. A version mismatch should be resolved in the dependency checkout, keeping the pins unchanged. Avoid directories containing the system path-list separator. The [reference record](VERIFICATION.md) describes which binaries were tested.

## 3. Rebuild the formalization

```sh
python -B -X utf8 rebuild.py ../disk-build --bin ../lean-bin --mathlib ../disk-mathlib --jobs 3
```

On Windows the same command works with the real bin and package paths quoted. For example, in PowerShell with `$Bin` and `$Packages` set to the two directory paths, use

```powershell
python -B -X utf8 rebuild.py ../disk-build --bin "$Bin" --packages "$Packages" --jobs 3
```

[rebuild.py](rebuild.py) copies just the nongenerated sources, four generators and [direct](direct.txt), [faces](faces.txt), [coordinates](lower.txt) and [weights](logs/weights.tsv) into an initially empty directory. It runs `root_gen.py`, `lower_gen.py` and `cert_gen.py`. The table generator runs on import. The 17 regenerated files are Tables, Root, Sat, Lower, Complete and Batch0 through Batch11. The driver fixes their line endings to the reference CRLF convention before byte comparison. All 46 proof modules plus Statement and Independent compile from scratch. Success ends with `PASS 48 modules including Statement and Independent` and creates `build.json`. Inspect `Natural.log`, `Complete.log` and `Independent.log` in that directory. Source scans supplement type checking. They cannot establish the theorem alone.

Use `--jobs 1` to reduce memory pressure. The toolchain and compiled libraries are separate from the project. Allow several GB of free working space for a full export audit in addition to dependencies. The source build does not require an external checker. It does require the compiler, its libraries, Git and the compiled dependency tree. A failed build leaves logs for inspection. Use another empty path to retry.

## 4. Export, inspect and replay

Use the **same** build directory, toolchain and package layout. In the following example `all` runs every stage. With the flat layout replace the Mathlib option as above.

```sh
python -B -X utf8 audit_lean.py ../disk-build --bin ../lean-bin --mathlib ../disk-mathlib --jobs 4 all
```

The [driver](audit_lean.py) can instead be run once per stage by replacing `all` with the name in the first column. Run `export` first. If an optional executable is unavailable, report that stage as untested. Each later stage verifies the stored hashes before use. All tools must be compatible with the selected Lean release. For this run the real bin directory contained all five auxiliary executables. Other platforms or distributions may lack one or more. The graph probe additionally requires the toolchain module `LeanExport.Parse`.

| Stage | Action |
|---|---|
| `export` | Use `leanexport` to write `original.ndjson` from Natural and `full.ndjson` from Independent. Only then compile [Challenge](audit/Challenge.lean) and export its three obligations to `challenge.ndjson`. Compare `exports.json` with the [reference](evidence/exports.json). |
| `graph` | Run [Integrity](audit/Integrity.lean) and [Probe](audit/Probe.lean), then [closure.py](audit/closure.py). Inspect `closure.log`, the TSV files, the two graphs and root-specific text lists. This strict reference check includes the original byte prefix, specific compiler-generated declarations and import paths. |
| `kernel` | Run `leanchecker` and `leanchecker-paranoid` on the original six-root export. |
| `compare` | Run `con-ron` and `con-leche` on the independent target and ten-root solution in verified mode. All three obligations must be justified. |
| `negative` | Change only the target's upper bound to three, keep names fixed and require con-ron to reject the mismatch in `AuditG.Upper` with exit code 1. The driver itself then exits successfully. |

For direct replay from the build directory, place the same real toolchain bin directory first on the executable search path. The four positive commands are

```sh
leanchecker --from-export original.ndjson
leanchecker-paranoid --from-export original.ndjson
con-ron --verified --jobs=4 --compare challenge.ndjson full.ndjson
con-leche --verified --jobs=4 --compare challenge.ndjson full.ndjson
```

The generated exports and package libraries are deliberately outside the source archive. The reference export hashes measure byte identity on one installation. If another build differs, inspect the version, source bytes, imported modules, signatures and checker results before drawing a mathematical conclusion. Keep the target and solution separate. Do not use a trusted-input flag for the comparison.
