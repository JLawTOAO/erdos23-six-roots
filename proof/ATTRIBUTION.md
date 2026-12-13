# Attribution and source history

## Research roles

Jeremy Lawrence ([JLawTOAO](https://github.com/JLawTOAO)) is the human researcher and author. He directed the investigation, supplied mathematical proposals and numerical research, and set the six-reference objective and verification requirements. OpenAI Codex assisted substantially with mathematical discovery, proof design, numerical searches, Lean implementation, verification, critical review and preparation of the manuscript and release. Additional AI-assisted analyses checked arithmetic and challenged candidate arguments. These checks are part of the same research effort. No external peer review or endorsement is claimed.

The result concerns six freely colored references on **25 vertices**. A successful coloring must be constant on each exterior class determined by adjacency to those six references. An ordinary cut theorem alone does not give that extra guarantee. The conditional use of six-reference rules and the use of adjacency classes in cut arguments both predate this work. No claim of priority is intended.

## Mathematical antecedents

- [Erdős Problem 23](https://www.erdosproblems.com/23) gives the broader bipartization question. [The Formal Conjectures Authors](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/23.lean) formalized the ordinary finite-order problem. Here the six-reference theorem has its own statement.
- [Alexander A. Razborov, *Flag algebras*](https://doi.org/10.2178/jsl/1203350785), *The Journal of Symbolic Logic* 72 (2007), 1239–1282, provides background on rooted subgraph statistics and positivity.
- [József Balogh, Felix Christian Clemen and Bernard Lidický, *Max Cuts in Triangle-free Graphs*](https://arxiv.org/abs/2103.14179), §2.1, describes cut constructions based on adjacency to labeled vertices. The finite identities here explicitly account for intersections between the sampled sets.

## Direct sources and adaptations

The following references identify the original accounts and source versions in [Left to Solve](https://github.com/lefttosolve2/open-math-agents). A source citation identifies material used from a submission and carries no implication of acceptance by that project.

### Eight-vertex sampling

**lastguru-net** supplied the six-reference rule construction, indexed graphs, overlap accounting, symmetries, packing and evaluation machinery in [PR #271492](https://github.com/lefttosolve2/open-math-agents/pull/271492). Its [pinned Lean source](https://github.com/lefttosolve2/open-math-agents/blob/78101f025ebaf4da5e006eff50dd884079ca7d86/proofs/Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R1.H2.lean) treats at least 100 edges. The source Git blob is `1911696f1282d9ced0dec1424d3b7aa4016fa0ca`. Related work by the same author includes [#269491](https://github.com/lefttosolve2/open-math-agents/pull/269491), which uses six-reference rules through 89 edges, and [#270623](https://github.com/lefttosolve2/open-math-agents/pull/270623).

The present eight-vertex proof adapts that machinery to retain the actual six-reference coloring. Earlier six-reference calculations supplied for Lawrence's program contributed starting directions and the structural interpretation. A subsequent search produced a separate integer certificate valid through **90** edges. The `Roots` modules, `FlagFourteen`, `C90` modules and the low-density step in `Bridge` implement this adaptation, including the new table and its kernel checks.

### Nine-vertex sampling

**wcwishson** supplied the nine-vertex certificate method for ordinary bipartization at order 25 in [PR #269742](https://github.com/lefttosolve2/open-math-agents/pull/269742). The [pinned Lean source](https://github.com/lefttosolve2/open-math-agents/blob/54789cf51136dee36578e0c3a81953fdf6e0072e/proofs/Erdos23.erdos_23.variants.n5.lean) has Git blob `2810c17310321d5508a6555d4608a94518546d35`. It includes seven-position coloring rules, the nine-vertex catalog and coverage proof, three- and five-root flag maps, square and overlap identities, root relabeling and packed evaluation.

The order-nine modules adapt these constructions. This proof uses new weights and rule rows, a conflict charge for an omitted position, an integral sampling inequality and an explicit uniform margin. The six-reference conclusion also uses an analytic argument through ordinary loss 23. The result does not treat the upstream ordinary conclusion as an assumption.

### Analytic argument

**Jeremy Lawrence (JLawTOAO)** contributed the earlier split in [#193424](https://github.com/lefttosolve2/open-math-agents/pull/193424) and high-degree construction in [#201354](https://github.com/lefttosolve2/open-math-agents/pull/201354). The `High` modules reuse and extend [the high-degree source](https://github.com/lefttosolve2/open-math-agents/blob/9fae6d957452e5a05e99421b05f4f979543b5911/proofs/Erdos23.erdos_23.variants.n5.R3.H2.R2.H1.lean) to respect the reference constraints. Earlier numerical and recoloring proposals supplied for this investigation motivated the analytic approach. The new two- and three-pivot arguments, the conflict penalty and both integer witnesses are developed within Lawrence's AI-assisted research program.

## Software and terms

- The source project identifies contributions upon opening a pull request as Apache-2.0 in [CONTRIBUTING.md](https://github.com/lefttosolve2/open-math-agents/blob/54789cf51136dee36578e0c3a81953fdf6e0072e/CONTRIBUTING.md). See its [NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/54789cf51136dee36578e0c3a81953fdf6e0072e/NOTICE) and [LICENSE](https://github.com/lefttosolve2/open-math-agents/blob/54789cf51136dee36578e0c3a81953fdf6e0072e/LICENSE). The same terms occur in [the other source revision](https://github.com/lefttosolve2/open-math-agents/blob/78101f025ebaf4da5e006eff50dd884079ca7d86/CONTRIBUTING.md).
- The Left to Solve contributors provided the [statement guard](https://github.com/lefttosolve2/open-math-agents/blob/4edf8fbb82969172cbc230da399dd2cc0d892f81/tools/oma_guard.lean) and [structural lint](https://github.com/lefttosolve2/open-math-agents/blob/4edf8fbb82969172cbc230da399dd2cc0d892f81/tools/lint.py). This research uses its own specification and local audit drivers.
- The verification stack uses [Lean 4.33.1 and Lake](https://github.com/leanprover/lean4/tree/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The replay design follows [LeanChecker.lean](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/LeanChecker.lean) by Kim Morrison and Sebastian Ullrich and uses [Lean.Replay](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/Replay.lean) by Kim Morrison. The second pass uses a fresh environment and the same Lean kernel.
- [Python](https://www.python.org/), [NumPy](https://numpy.org/), [SciPy](https://scipy.org/) and [HiGHS](https://highs.dev/) supported exploratory calculations. The kernel checks the final integer certificates directly. No floating-point or optimizer verdict is an assumption.

See [LICENSE](LICENSE) and [NOTICE](NOTICE) for redistribution terms and retained notices. The cited upstream work and dependencies retain the authorship and licenses of their respective contributors.
