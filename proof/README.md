# Six references suffice on 25 vertices

Jeremy Lawrence • v1.0.0 • December 2026

The theorem in `lean/Universal.lean` is `SixRoots.universal_six`. Every triangle-free simple graph on Fin 25 has a Boolean coloring with at most 50 ordered monochromatic adjacent pairs. There is a set of exactly six vertices such that the color on the remaining vertices is a function of their adjacencies to those six. The six colors at the references are unrestricted. Read `lean/RootTheory.lean` and the independently written `lean/SpecClosure.lean` for the precise condition. No bound on density, ordinary loss or degree is assumed.

## Rebuild

The verification target is x86-64 Linux with Bash, GNU coreutils, Python 3.11 or newer (standard library), Lean and Lake. Set FC to a built [formal-conjectures checkout at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). That project supplies a pinned environment, including Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The code imports only Lean and Mathlib from it. The toolchain is Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. With an existing Elan installation, a new checkout can be prepared as follows in a new directory with network access.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
export FC="$PWD/formal-conjectures"
(
  cd "$FC"
  git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
  lake exe cache get
)
```

Use a fresh output path for each run. From the directory containing this file, with FC set and the pinned imports available, run

```sh
sha256sum --quiet -c MANIFEST.sha256
bash verify.sh "$PWD/../six-clean"
```

The script checks the three input hashes in `inputs.sha256`, builds from sources in order with one thread and audits the named theorems and the statement guard. A second pass reads the resulting local objects as data. It replays the needed declarations with Lean.Environment.replay on a fresh Lean/Mathlib base. It also tests an incompatible type and checks the transitive set of axioms. Only propext, Classical.choice and Quot.sound are allowed. Inspect audit.json, GuardAll.log and kernel.log in the build directory. Kernel checking the finite inequalities takes time. Budget several hours and at least 8 GiB of free memory. No solver, remote service, custom plugin, or precompiled local proof is needed.

The two integer certificates are embedded in the Lean modules, including the C90 and U series. The UBlock files cover the 1,897 graph comparisons. `audit/KernelClosure.lean` and `audit/logs.py` are verification tools outside the proof. All authorship and source notices are in ATTRIBUTION.md, NOTICE and LICENSE. This is a standalone verification, independent of upstream project acceptance.
