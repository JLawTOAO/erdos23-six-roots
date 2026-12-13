# Verification of version 1.0.0

**Accepted locally by Lean 4.33.1.** The full statement is [SixRoots.universal_six](../proof/lean/Universal.lean), checked against [SpecClosure.universal](../proof/lean/SpecClosure.lean). This release is a standalone research artifact. No upstream CI acceptance, independent proof assistant or external peer review is claimed.

## Reproduction record

| Check | Observation |
| --- | --- |
| Input | [six-roots-proof-v1.0.0.zip](https://github.com/JLawTOAO/erdos23-six-roots/releases/download/v1.0.0/six-roots-proof-v1.0.0.zip), identical to the files under `proof/` |
| SHA-256 | `af5ed9e8d8bb20449ce8f74991b6320b06f18679650952288e4594a9a65fad32` |
| Clean start, UTC | 2026-12-13T09:20:47Z |
| Source compilation complete, UTC | 2026-12-13T10:34:24Z |
| Replay and checks complete, UTC | 2026-12-13T11:45:10Z |
| Wall time, whole seconds | 8663 |
| Peak resident memory, KiB | 6702780 |
| Modules compiled | 103 with no previously built local proof objects |
| Distinct named axiom reports | 521 |
| Kernel replay | 4403 local declarations from 101 modules |
| Transitive traversal | 14860 names including the independent type confirmation |
| Axioms reached | `propext`, `Classical.choice`, `Quot.sound` |
| Strict comparisons | 1,897 nine-vertex representatives in 128 contiguous batches |
| Structural lint | 102 of 102 mathematical modules passed the scoped check below |
| Integer replay | Byte-for-byte match to [expected.txt](../integers/expected.txt) |

The build used x86-64 Linux with Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and the environment of Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The [input hashes](../proof/inputs.sha256) identify the toolchain and Lake manifests. The [verification script](../proof/verify.sh) enforces the compiler version and uses a single thread. The proof imports only Lean, Mathlib and its own listed modules. It does not import the Formal Conjectures problem statement.

## What was checked

- **Source build.** The verifier checked [the proof manifest](../proof/MANIFEST.sha256), compiled the [ordered modules](../proof/order.txt) from an empty output directory, and hashed source and output objects before and after replay. The [audit record](audit.json) contains per-module source hashes, wall times, warning counts and named axiom results. Compiler warnings are counted separately from errors.
- **Exact statement.** [GuardAll](../proof/lean/GuardAll.lean) applies the adapted Left to Solve guard. The [guard transcript](GuardAll.log) records this check. The graph has type `SimpleGraph (Fin 25)` and the sole graph premise is `G.CliqueFree 3`. A six-element set and one Boolean coloring witness both the bound and the implication for every pair of exterior vertices. No predicate constrains the six reference colors separately.
- **Fresh replay.** [KernelClosure](../proof/audit/KernelClosure.lean) imports a [clean base](../proof/audit/base.txt) without local proof modules. It reads the compiled constants as data, follows dependencies and replays the needed local declarations using Lean's kernel. The same proof term must fail at type `False` for a declaration type mismatch and succeed at the separately specified type. The verifier walks the confirmed declaration's dependencies, including imported constants, and rejects any other axiom. See [kernel.log](kernel.log) and the [receipt](receipt.json). This is a second check with the same kernel.
- **Arithmetic.** Lean verifies the sampling identities, isomorphism transport, flag symmetries, packed arithmetic, conflict accounting, finite coverage and global contradiction. The [Python check](../integers/README.md) also reconstructs the order-nine arithmetic via signed and packed calculations. It independently generates the final 24,149 extensions, checks their isomorphisms and verifies the maximum score of −38,011,242,656,052,426,746,880. Its tests on graphs of order 25 are diagnostic. The packaged replay ran under Python 3.12.3 in 35.95 seconds with peak resident memory of 40,332 KiB. The proof for all graphs uses Lean.
- **Scope.** The proof of the result needs no external answer file, native evaluation oracle, or conjectural optimization hypothesis. The reported margin applies to the supplied integer certificate. No claim of optimality of that margin or of the number of references follows.

## Commands

Use the [proof instructions](../proof/README.md) to prepare `FC`. From a fresh release tree with unused paths for the outputs, run

```sh
sha256sum --quiet -c MANIFEST.sha256
bash proof/verify.sh "$PWD/../six-clean"
python3 -B integers/replay.py > ../six-integers.txt
cmp ../six-integers.txt integers/expected.txt
```

For the separate structural check, obtain [tools/lint.py at the pinned revision](https://github.com/lefttosolve2/open-math-agents/blob/4edf8fbb82969172cbc230da399dd2cc0d892f81/tools/lint.py) and run

```sh
python3 -B verification/lint-public.py proof /path/to/lint.py > ../six-lint.json
```

The [adapter](lint-public.py) verifies the upstream tool's SHA-256 before use. It checks each mathematical file as a stand-alone body, removing local and Lean imports and display commands, and scoping numeric heartbeat and recursion options to declarations for this check. The guard itself is verification tooling. [lint.json](lint.json) gives hashes of both views. Lean elaborated and checked the original release files with their actual imports and options.

The root manifest covers all tracked files except itself. The release asset checksums cover the proof archive, the complete source archive and the PDF. The recorded build times describe one run and can vary by machine.
