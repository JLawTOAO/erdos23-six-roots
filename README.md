# Six references suffice for cuts in triangle-free graphs on 25 vertices

**Jeremy Lawrence** · [Paper](paper/six-roots.pdf) · [Theorem](proof/lean/Universal.lean) · [Verification](verification/README.md) · [Release v1.0.0](https://github.com/JLawTOAO/erdos23-six-roots/releases/tag/v1.0.0)

Choose six vertices of a graph and order them. Each remaining vertex can answer six yes-or-no questions, one per reference. Is it adjacent to the first reference? To the second? And so on. The answers form its **mask**.

**Theorem.** In every triangle-free simple graph on 25 vertices, one can choose six distinct references and a two-coloring so that

- vertices outside the six with the same mask have the same color, and
- at most 25 undirected edges have endpoints of the same color.

The reference colors and the lookup rule for the other 19 vertices can be chosen together for the given graph. The six references themselves need not follow the rule. For example, if two exterior vertices both have mask `101001`, the coloring must give them the same color, even if their adjacencies elsewhere differ.

Removing the monochromatic edges leaves a bipartite graph. The ordinary 25-vertex version of [Erdős Problem 23](https://www.erdosproblems.com/23) asks only for the deletion bound. Here the **same coloring** satisfies that bound and the mask constraint. No density or degree hypothesis is imposed. The theorem concerns order 25 only. It leaves open whether fewer references always suffice.

## Where the proof lives

```lean
theorem SixRoots.universal_six (G : SimpleGraph (Fin 25))
    (tf : G.CliqueFree 3) : SixRoots.Has G 6
```

[RootTheory](proof/lean/RootTheory.lean) defines `Has` using a set of cardinality six and one Boolean coloring. Each monochromatic edge contributes two ordered adjacencies, so a bound of 50 is equivalent to at most 25 undirected monochromatic edges. [SpecClosure](proof/lean/SpecClosure.lean) spells out the quantifiers separately. The statement guard and fresh kernel replay check the result against that specification.

The proof has two main steps.

1. If the minimum ordinary loss is at most 23, [compression](proof/lean/TwentyThree.lean) gives the desired six-reference coloring. This uses an eight-vertex certificate through 90 edges and analytic arguments about neighborhoods and optimal cuts.
2. Otherwise, dropping one position from a seven-position coloring rule can create conflicts. A conflict is a pair of exterior vertices with equal retained masks and different colors. Under failure, every coloring has loss plus twice the conflict count at least 26. [Exact sampling](proof/lean/ULift.lean) and [1,897 kernel-checked comparisons](proof/lean/Universal.lean) contradict this inequality.

See the [editable manuscript](paper/manuscript.md) for the argument and the [formal sources](proof/lean/) for the full case analysis.

## Reproduce

From a fresh release tree on Linux, check the files and run the separate integer calculation using Python 3.11 or newer.

```sh
sha256sum --quiet -c MANIFEST.sha256
python3 -B integers/replay.py > ../six-integers.txt
cmp ../six-integers.txt integers/expected.txt
```

For the full proof, follow the [pinned environment instructions](proof/README.md). With `FC` pointing to that built checkout and a new output path, run

```sh
bash proof/verify.sh "$PWD/../six-clean"
```

This builds the Lean sources sequentially, checks the exact statement and replays the dependency closure on a fresh Lean/Mathlib environment. The [integer replay](integers/README.md) is a second implementation of the finite arithmetic. Its output is never imported as a proof. The [verification record](verification/README.md) includes the exact versions, scope, timings and accepted axioms. The proof-only ZIP attached to the release is the input to the clean verification.

## Authorship, sources and citation

Jeremy Lawrence is the human researcher and author. OpenAI Codex contributed substantially to mathematical investigation, implementation, checking and writing. The proof adapts **wcwishson**’s nine-vertex method and **lastguru-net**’s six-position rules and eight-vertex machinery. Lawrence’s earlier high-degree construction also enters. See [detailed attribution](ATTRIBUTION.md) and [related work](RELATED-WORK.md). No claim of priority or external peer review is made.

Please cite Jeremy Lawrence, *Six references suffice for cuts in triangle-free graphs on 25 vertices*, version 1.0.0 (2026). [Citation metadata](CITATION.cff) · [Apache License 2.0](LICENSE) · [Third-party notices](NOTICE) · [Embedded fonts](paper/FONT-NOTICE.txt)
