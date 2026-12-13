# Replaying the order-nine inequalities

This arithmetic cross-check covers every triangle-free graph on **nine** vertices up to isomorphism. The Lean proof lifts the inequalities to graphs of order 25. This script reads Lean source as data, without loading compiled modules or executing proof code. It requires Python 3.10 or later and only the standard library.

From the release root, run

~~~sh
python3 -B integers/replay.py
~~~

The default input is `proof/lean/`. To use a separate copy, run `python3 -B integers/replay.py --proof /path/to/proof`. Run with assertions enabled. Optimized Python modes are refused. The program writes a transcript to standard output and returns a nonzero exit status on error. Compare the output with [expected.txt](expected.txt).

A successful run ends with all 1,897 signed scores strictly negative. With zero-based indices in the packed catalog, the largest score is −38011242656052426746880 at 48 and the smallest is −1088348867886362718273219072 at 198. The check also reads the positive uniform margin from `UMargin.lean` and requires it to be the negative of the largest score.

## What is being compared

- [whole9.json](whole9.json) contains the signed, uncompressed witness. Its 104 square rows and 506 other rows have integer weights. The field `power` records a scaling choice. No division by a floating-point scale is required.
- The proof files supply the graph catalogs, invariant flag maps, packed vectors and rule tables. The script reconstructs the compact orbit record from these literals and compares its canonical SHA-256 digest with the recorded digest. No external catalog or solver is needed.
- [whole9scores.json](whole9scores.json) is a separate vector of reference outputs. The script consults it only after computing the scores and testing the margin. All three digests are recorded in [replay.py](replay.py). Keep the JSON bytes unchanged.

## Independent calculations

1. **Coverage.** Starting with the empty graph, adjoining a vertex with any independent neighborhood produces precisely the triangle-free one-vertex extensions. The script checks all independent subsets by two methods, then matches each extension by an explicit adjacency-preserving bijection. It rejects duplicate catalog classes and requires a witness for every listed class. At the last step 24,149 extensions give 1,897 classes. It checks the 128 comparison intervals, the adjacency-matrix expansion, all root subsets and the ordering tables for every labeled triangle-free root graph.
2. **Squares.** The script recomputes the signed Gram matrices by ordinary integer products. It decodes all 1,285 biased vectors, checks all 57,732 same-block unordered products, and tests the flag maps under every root automorphism and every exterior permutation. A pair of exterior subsets with union size `s` at root order `k` occurs in `choose(25−k−s, 9−k−s)` samples. The replay multiplies this by the stored weight and requires `9! × choose(25−k, 9−k)` for every ordered pair, including repeated subsets.
3. **Signed rules.** For each of 107 seven-vertex types, the script adjoins two labeled vertices in all legal ways, checks the resulting class and counts its isomorphisms. A fixed embedding of the seven vertices leaves two possible labelings of the pair. This explains the division by two. The embedding multiplicities are compared with direct subset counts for every class and root type. The resulting cut and integral moment contributions are scaled by 72.
4. **Packed rules.** The replay independently traverses every five-subset of each nine-vertex graph and every ordered pair of additional roots. It checks the 28,672 keys, all 706 packed rows, their relabeling under the entire five-root automorphism groups, the generator maps and their inverse indices. It recomputes the integral moment offset and conflict charges. The two traversals must give exactly the same aggregate cut and moment contribution on each graph.
5. **Transfer tests.** There are 18 sampled exterior vertices and 153 unordered pairs. Each exterior vertex appears in 17 pairs. If a rule omits one of seven positions, that vertex is among the **19** whose six-bit masks constrain their colors. An unordered pair with the same retained mask and different colors adds four to the ordered loss statistic. This includes conflicts with the omitted vertex, even on nonedges. The replay compares direct counts against the pair formulas on 642 deterministic test graphs, for 464,508 row-pair tests. Separate malformed-input tests check rejection of incorrect omissions, weights, vectors, losses and attachment charges.

Only the finite nine-vertex score comparisons are exhaustive over graph classes here. The 25-vertex transfer tests are diagnostics. The script is a reader for this release's specific literal formats. The [Lean verification](../proof/README.md) checks the formal statement, global identities and analytic hypotheses independently of Python.

## Attribution

Jeremy Lawrence developed this research with substantial assistance from OpenAI Codex. The table conventions and sampling methods draw on [wcwishson's nine-vertex submission](https://github.com/lefttosolve2/open-math-agents/pull/269742) and [lastguru-net's six-reference work](https://github.com/lefttosolve2/open-math-agents/pull/271492). See [attribution](../proof/ATTRIBUTION.md), [notices](../proof/NOTICE) and the [Apache License, Version 2.0](../proof/LICENSE).
