# Clean build · 28 November 2026

[Download the build record (ZIP)](build-log.zip).

| Command | Wall time | Result |
|---|---:|---|
| `lake exe cache get` | 1 min 37 s | Exit 0; nine dependencies fetched; 9,046 Mathlib cache files restored |
| `lake build LinftySVP FastersvpLean` | 52 min 57.17 s | Exit 0; 23,571 jobs |

The project started with an empty build directory (no `.lake`). The run used
[Lean 4.36.0-rc1](../../lean-toolchain), Git 2.47.1 and the nine dependency revisions recorded in the
[Lake manifest](../../lake-manifest.json), which Lake fetched itself. Maximum resident set size for a
single process: 90,687,436 KiB (86.49 GiB).

`FastersvpLean` is named as a second target because no module of `LinftySVP` imports the root file
`FastersvpLean.lean`.

## Kernel checks

The build log reports exactly `[propext, Classical.choice, Quot.sound]` for each of these
declarations. It contains no `declaration uses 'sorry'` diagnostics and no errors.

| Check | One shortest vector | All shortest vectors |
|---|---|---|
| Log-cost RAM | `theorem_1_1` | `allShortest` |
| Word RAM | `theorem_1_1_wordRAM` | `allShortest_wordRAM` |
| Compilation preserves the output distribution | `theorem_1_1_compiled` | `allShortest_compiled` |

## Archive contents

`build.log` contains the complete Lake output, including its 3,231 warnings, the axiom reports and
the resource measurements. `cache.log` records the dependency fetch and the Mathlib cache step.
`dependencies.txt` lists the dependency commits and `timing.txt` records elapsed times and exit
codes. Lake's dependency fetch needs a recent Git.

Archive SHA-256: `2ee92ba5bbada7470cdce6b8da86cd19890eaebc5f50b59911dfff0fca5d6e2e`.
