# Six references suffice for cuts in triangle-free graphs on 25 vertices

Jeremy Lawrence

13 December 2026 · Version 1.0.0

### Abstract

A cut colors each vertex of a graph with one of two colors. Its loss is the number of edges whose ends have the same color. We prove that every triangle-free graph on 25 vertices has a cut of loss at most 25 in which the colors of 19 vertices are determined by their adjacencies to the other six. The same six vertices work for the entire cut. The proof first compresses cuts of ordinary loss at most 23. Above that threshold, a penalty for disagreements lets us use seven-position sampling rules while enforcing a six-reference conclusion. A Lean 4 formalization checks the combinatorial arguments and the finite integer inequalities.

## 1. The statement

Let G be a simple undirected graph on a vertex set V of size 25. Write N(x) for the open neighborhood of x and e(S) for the number of edges with both ends in S. A reference set T assigns each exterior vertex x a mask N(x) ∩ T. Call a Boolean coloring c **determined by T** if, for all x,y outside T,

> N(x) ∩ T = N(y) ∩ T   implies   c(x) = c(y).

We impose no condition on the colors of the vertices of T. For a coloring c, write L(c) for the number of monochromatic edges and β for the minimum of L(c) over all Boolean colorings.

! **Theorem 1.** If G is triangle-free, there exist a set T of exactly six vertices and a coloring c determined by T with L(c) ≤ 25.

The conclusion is about one coloring. In particular, the six coordinates can be inspected in any fixed order, and a single lookup function on six bits suffices to color all remaining vertices. Deleting the monochromatic edges yields a bipartite subgraph on the same vertex set. Thus the theorem implies the ordinary order-25 case of Erdős Problem 23 [1, 2].

<!-- page -->
## 2. Forgetting the seventh bit

Consider a rule that colors vertices by their adjacencies to seven ordered positions. Forgetting the last position may identify previously different masks. Even if the rule gives a good cut, two vertices whose colors disagree may now have the same mask. The omitted vertex also becomes an exterior vertex.

<!-- mask-figure -->

Write C(T,c) for the number of unordered pairs of distinct vertices outside T with equal masks and unequal colors. Count pairs whether or not they are edges. We will prove the following intermediate statement.

! **Lemma 2 (compression).** If G is triangle-free and β ≤ 23, some coloring determined by six references has loss at most 25.

Suppose Theorem 1 fails. Lemma 2 gives β ≥ 24. For every six-set T and **every** coloring c, we now have

> L(c) + 2 C(T,c) ≥ 26. | 1

If C is zero, the coloring is determined by T and failure gives L(c) ≥ 26 by integrality. If C is positive, the penalty contributes at least two. The coefficient in (1) is the entire gap between these two thresholds.

Sections 3–7 give the proof of Lemma 2, summarizing the longer case analyses by their precise Lean lemmas. Sections 8–10 combine (1) with additional nonnegative sums. An integer certificate makes their combined local score strictly negative on every triangle-free nine-vertex graph. Exact summation then contradicts (1). We do not assume an upper bound on β.

<!-- page -->
## 3. Two initial restrictions

Suppose Lemma 2 fails for a triangle-free graph G with β ≤ 23. Write m for its edge count. We can use fewer than six references in any construction. Enlarging a determining set preserves the condition, since fewer pairs need to be compared and the additional bits only refine the masks.

### The cutoff at 90 edges

We use a separate eight-vertex certificate, adapting lastguru-net’s construction [5]. Fix six ordered roots and their colors, and assign a Boolean value to each exterior mask. For the resulting coloring let I count ordered monochromatic adjacencies among the roots. Let a(x) count monochromatic edges from x to the roots and let b(x,y) indicate a monochromatic exterior edge. For an **ordered** pair of distinct exterior vertices score

> I + 38 a(x) + 342 b(x,y) − 52. | 2

There are 19 exterior vertices. Each appears first 18 times, and 38 × 18 = 2 × 342. The sum of (2) is therefore 342 × (2L(c) − 52). A second inequality follows by applying the first three terms to all edges, independently of color, and subtracting their sum over the pairs from 342 × 180 whenever m ≤ 90.

In particular, a pricing term for the edge bound may be used without imposing a sparsity hypothesis on individual eight-vertex samples. Only the sum of the terms over the graph needs the bound on m.

For an integer statistic z on the exterior, summing z(x)² + 18 z(x)z(y) over those same pairs gives 18 times the square of the sum of z. Further nonnegative terms come from vector sums over extensions of four roots by two vertices. The eight-vertex table combines these inequalities and checks relabelings, overlaps and coverage. Its local coefficients are strictly negative, whereas some sample has positive frequency. See `SixDense.pairScore_sum`, `Six89.Low90.small` and `Six89.sparse_six90`. Consequently m ≥ 91.

### Large neighborhoods

Let x have maximum degree d ≥ 12 and set D = N(x), R = V ∖ (D ∪ {x}). The cut isolating D is determined by x. Since D is independent, its loss is e(R). Hence e(R) ≥ 26. Mantel’s bound gives |R| ≥ 11, so d is 12 or 13. The next construction rules out both.

<!-- page -->
## 4. Rules from an optimal cut

For b in R color N(b) ∩ R one, and the rest of R and x zero. Each vertex in D chooses its cheaper color independently, taking one on ties. A vertex with j neighbors in R, of which t have color one, pays t for one or j + 1 − t for zero. Its preferred color is one whenever it sees b. If at most five additional vertices receive one, those exceptions and b suffice as references.

Otherwise start D at one. At most d − 6 exceptions prefer zero. Keep x, b and up to four of the most profitable exceptions as references. This retains at least two thirds of the total saving if d = 12 and at least half if d = 13. For d = 12 with at least two neighbors of b in D, it retains all the saving. A vertex v in R belongs to these trial neighborhoods exactly dᵣ(v) times, where dᵣ(v) is its degree in G[R]. The resulting second-moment bounds exclude both cases. See `Split11.paletteAverage` and `Split11.highSix`, extending [7].

Thus every degree is at most eleven. At the ends of an edge the two open neighborhoods are disjoint and independent. Color them oppositely. If their sizes sum to at least 20, greedy extension through at most five vertices pays at most five per vertex. One class adds at most two exceptions and is specified by its neighborhood center and those exceptions. Hence every adjacent degree sum is at most 19. The related lemma `anchor` uses a sum of at least 14 if at least m − 51 edges join the neighborhoods. At most eleven vertices remain and the cost is at most half of 51, rounded down. One side acquires at most five vertices, so its center and these exceptions suffice.

### Corrections

Take an optimal cut X,Y and put E = m − β. For i in X write hᵢ and cᵢ for its internal and crossing degrees and δᵢ = cᵢ − hᵢ for its surplus. The analogous notation applies on Y. Optimality gives δᵢ ≥ 0. Moving an independent group from one side to the other increases loss by its total surplus, since no edge can have two moving ends. A vertex of surplus zero is a tie.

| Ordinary loss β | Allowance k | Crossings E ≥ |
| At most 21 | 4 | 70 |
| 22 | 3 | 69 |
| 23 | 2 | 68 |

In each row β + k ≤ 25. Prediction errors can be corrected by making the affected vertices references. We may also leave an independent set of errors on one side uncorrected if its total surplus is at most k.

<!-- page -->
## 5. Pivots, ties and balance

Put t = |Y|. Predict membership in Y by adjacency to a pivot i in X. The number of errors outside the pivot is hᵢ + t − cᵢ = t − δᵢ. Five corrections are available, so failure gives δᵢ ≤ t − 6. With adjacent pivots i,j in X use adjacency to either. Their neighborhoods are disjoint, and both pivots are already among the errors. For U a subset of the internal neighbors of i other than j with total surplus at most k, failure now gives

> 7 + δᵢ + δⱼ + |U| ≤ t. | 3

Indeed, after leaving U in error, the reference count, including both pivots, is t − δᵢ − δⱼ − |U|. It must be at least seven. If j has maximum surplus M among the internal neighbors of i and cᵢ + M > t − 6, put r = t − 6 − δᵢ − M. Then 1 ≤ r ≤ hᵢ − 1. Correcting all but r of the other neighbors shows rM > k. These are `Frame.pair` and `Frame.star`.

Call i **ready** if cᵢ = t − 6 and all its internal neighbors are ties. Shift those neighbors together. They form an independent set, and now i misses exactly six vertices on the opposite side. If any miss could change sides at cost at most k, five references would correct the other misses. Thus each missed y satisfies

> δ(y) > k + 2 |N(y) ∩ N(i) ∩ X|. | 4

The factor two accounts for changing a crossing edge to an internal one. This is `Frame.cover`. Both (3) and (4) apply to every optimum.

### Balance lemma

Under failure each optimum has sides A,B of sizes 12,13 respectively, and each B vertex has crossing degree at most six. In `SixRoots.Pivot`, sizes follow from `Case.balanced`, `Case.balanced3`, `Case.balanced2` and degree caps from `Case.ct`, `Case.ct3`, `Case.ct2`. In particular no tie lies in A, and B contains no two independent ties. Otherwise a free shift would contradict balance.

The critical boundary is 11 against 14. The pair and star tests bound every crossing degree on the larger side by five, using `Case.five2` for allowance two. The total shortfall from 70 is at most 4 − k. The shift of ties, (4), and joint-neighborhood bounds exclude this boundary in `Case.not11`, `Case.not11three` and `Case.ordinaryImpossible`.

To see the constraint behind the last step, every missed vertex of surplus at most k is forbidden by (4). Such a vertex on the smaller side therefore has to meet every ready pivot of the opposite side. The proofs bound this common incidence using the shifts above.


<!-- page -->
## 6. Finishing the compression argument

### Two pivots and a common set of errors

Suppose the internal neighbors of every vertex in P ⊆ A lie in a fixed independent set of total surplus at most k. Two pivots in P together see at most eight B vertices. Otherwise at most four misses in B need individual correction. All remaining internal errors can be moved together within the allowance. If each vertex of P sees at most six B vertices and the crossing sum E′ of P exceeds 5|P|, some vertex sees six. These six receive at most 36 incidences from P. Each other pivot contributes at most two outside this neighborhood. Therefore

> E′ ≤ 36 + 2(|P| − 1). | 5

This is `Frame.capacity`. In each of the following cases there is a small set of centers covering all internal edges of A. Use (5) on the remaining vertices.

**Allowance four.** A ready vertex in B exists. Its six misses in A have surplus at least five, and the other six A vertices are independent. The pair bounds force each A edge to meet a surplus-one vertex. These vertices form an independent set of size at most one, and every A vertex has crossing degree at most six. Removing at most one center leaves at least 64 crossings, too many for (5). See `Case.forest`.

**Allowance three.** With a ready vertex in B, a surplus-two vertex in A would cost at least four units of crossing capacity, including its internal neighbors, whereas 72 − E ≤ 3. The surplus-one centers are independent, number at most three and cover the A edges. If there are three, their crossing sum is at most e(A) + 3 ≤ 15. Thus E′ ≥ 54, while (5) gives at most 52. With fewer centers use E′ ≥ 69 − 6|A ∖ P|. Without a ready vertex, B needs at least 17 internal edges, leaving at most five in A. There is then at most one center and the same capacity argument applies. These reductions, including the cap of six on crossing degrees, are proved in `Case.ready_three_false` and `Case.unready3`.

### Allowance two

It remains to exclude β = 23. Here E ≥ 68. The two main bounds are that when e(A) ≤ 10, every A vertex has crossing degree at most six, and that a B side without a ready vertex has e(B) ≥ 16. See `Case.lightSix2` and `Case.unreadyMany2`.

<!-- page -->
## 7. The critical two units

First suppose e(A) ≤ 7. All internal edges of A meet the set of centers with surplus at most two. Indeed, the remaining possibility in (3) is an edge between two surplus-three vertices, excluded by `Case.noTriple2`. The support lemma `LightCut.two` bounds the number of centers by two. If there is at most one center, or two independent centers of total surplus at most two, use (5).

For the other pairs of centers let P be the ten noncenters. For each B vertex write x,z for its numbers of neighbors in P and among the centers. The inequality x² + 6(x + z) ≤ 10x + 12 holds for z ≤ 2 and x + z ≤ 6. It follows by substituting the largest feasible z. The summed pair bound in `LightCut.links` then gives 9E′ ≤ 508 for independent centers with a surplus-two center, but E′ ≥ 58. For adjacent centers it gives 9E′ ≤ 492, but E′ ≥ 56. Thus `Case.light2` excludes e(A) ≤ 7 altogether.

### The final incidence count

Now e(B) ≤ 15. Choose a ready i in B, with six misses M in A. Each miss has surplus at least three. For j in B let uⱼ count its neighbors in M. Let Z be the B vertices of surplus at most two, T′ the nonisolated vertices in G[Z], and Q those in T′ with uⱼ < hⱼ. Put p = |T′| and q = |Q|.

The internal neighbors of i are independent ties with no edges to Z (`Base.safe`). Leave them and s internal neighbors of j of total surplus at most two in error. Then uⱼ + s ≤ hⱼ + 1 (`Base.double`). Use s = 1 on T′ and s = hⱼ outside Z (`Base.outCap`). The three-pivot bound in `Base.triple` forces T′ ∖ Q to induce a matching and isolated vertices.

A vertex has internal degree at most five, since its surplus is nonnegative and its total degree is at most eleven. Edges of G[Z] incident with Q thus number at most 5q. Applying the matching bound to the remaining edges and Mantel’s bound to all of T′ gives

> e(Z) ≤ min(15, ⌊p²/4⌋, 5q + ⌊(p − q)/2⌋) ≤ p + q + 4.

The last inequality is a bounded integer check in `Base.thinCore`. The sum of hⱼ over Z is at most e(B) + e(Z), and uᵢ = 0. The extra unit saved on Q yields

> ∑ uⱼ ≤ 12 + e(B) + e(Z) − p − q ≤ 16 + e(B). | 6

Since A ∖ M is independent, summing internal degrees on M counts at least e(A) edges. Its surplus sum is at least 18. Hence (6) and e(A) + e(B) = 23 force e(A) ≤ 10. The six remaining A vertices supply at most 36 crossings, giving ∑ uⱼ ≥ 68 − 36 = 32. But (6) gives at most 31. This is `Base.impossible`, completing Lemma 2.

<!-- page -->
## 8. From seven positions to six

Return to (1). We can now score a rule even when its output depends essentially on a seventh position. This is useful because a fixed rule gives one coloring on the entire graph, so its cost can be averaged exactly over all exterior pairs.

Fix seven distinct ordered vertices. Keep the first six as T and write w for the seventh. Give all seven individual colors. Color every other vertex by a function of its seven adjacency bits. Let I be the ordered monochromatic count within the seven positions. Define

- a(x) as the number of monochromatic edges from x to the seven positions, plus two if x and w conflict relative to T.
- b(x,y) as one for a monochromatic edge, two for a conflict relative to T, and zero otherwise. The first two events are disjoint.

For an **unordered** pair of the 18 remaining vertices use the score

> I + 18(a(x) + a(y)) + 306 b(x,y) − 52. | 7

There are 153 pairs. Every x appears 17 times and 18 × 17 = 306. The sum of (7) therefore equals

> 153 [2L(c) + 4C(T,c) − 52] ≥ 0. | 8

Here w is outside T, so omitting its conflicts would invalidate the calculation. Any fixed conflict with w contributes 17 × 36 = 612. A conflict between two of the other 18 contributes 612 in its unique pair. Each monochromatic edge contributes 306 in total. The threshold is 52 because ordered loss is even.

### Integral statistics

For any integer-valued statistic f of an exterior mask, put u = ∑ f(x) over the 18 vertices. For any integer k the product (u − k)(u − k − 1) is nonnegative. With a = f(x) and b = f(y), give the sampled pair the score

> 306ab + 9[a² + b² − (2k + 1)(a + b)] + k(k + 1). | 9

The sum of (9) is exactly 153 times that product, by expanding u². Replacing f by f + h and k by k + 18h leaves each individual score unchanged. This shift allows the evaluator to use unsigned digits for signed statistics.

<!-- page -->
## 9. Relabeling and square terms

### Counting each presentation

For a nine-set, the cut component uses all 126 choices of five base vertices. Choose labels putting each base into its prescribed five-vertex type. The four remaining vertices give 12 ordered choices of the sixth and seventh positions. The remaining pair is unordered.

Fixing the five-set and the ordered extension first leaves the 153 pairs in (7) and (9). In particular, the coloring of any vertex must be fixed before that pair is sampled. A change of base labeling acts on five coordinates of every mask, leaving the sixth and seventh positions fixed. It preserves agreement after forgetting position seven. The proof checks permutations of the weighted rows under generators of these label changes, including inverse maps. Thus the sum does not depend on how ties between valid labelings are resolved. See `packet_perm`, `extension_perm` and `cut_lift` in `U9.Eval`.

### Squares with overlap

For a root set of size k = 3 or 5, associate a vector v(A) to the rooted type obtained by adding an unordered exterior set A, of size three or two respectively. The sum over ordered pairs A,B of their inner products is

> ∑ ⟨v(A), v(B)⟩ = ‖∑ v(A)‖² ≥ 0. | 10

The sum includes A = B and every possible partial overlap. Let r = |A ∪ B|. Each ordered pair occurs in exactly C(25 − k − r, 9 − k − r) nine-sets containing the roots and both extensions. Here C(n,j) denotes a binomial coefficient. Use the sample weight

> W(k,r) = 9! C(25 − k,r) / C(9 − k,r). | 11

Multiplying by the number of containing samples gives 9! C(25 − k,9 − k), independent of r. This identity, and the integrality of W, are checked in `USampleBasis`. Thus every ordered pair has the same aggregate coefficient before applying (10). The label invariance of the flag vectors is checked separately.

The actual vectors are represented with offsets and opposite signed coordinates. Their squared norms enter with positive scaling. For background on such positivity arguments see [4]. The packed rule table already accounts for relabeling multiplicities. The score takes each five-set once and each ordered extension once.


<!-- page -->
## 10. Finite verification and contradiction

For a nine-vertex graph H denote the two square contributions, including their root sums, by S₃(H) and S₅(H). Denote the weighted sum of the rows in (7) and (9), with the root and extension sums from Section 9, by R(H). In the units of the integer certificate define

> F(H) = S₃(H) + S₅(H) + 72 R(H). | 12

The coefficients of the individual rules are nonnegative. Summing (12) over all nine-subsets of V gives a nonnegative integer under the counterexample assumption, by (8)–(11).

### Checking a finite table

Remove a vertex of minimum degree from a triangle-free graph. Its neighborhood is independent in the remainder. The coverage proof proceeds inductively by adjoining an independent neighborhood, subject to the justified degree tests, and checking an isomorphism to a representative. It starts with the empty graph. Completeness is essential. Having exactly one copy of each type is unnecessary for the sign argument.

| Quantity | Count |
| Nine-vertex representatives | 1,897 |
| Three- and five-sets per nine-set | 84 and 126 |
| Nonempty labels in the weighted rule table | 405 |
| Coloring rows after relabeling and aggregation | 420 |
| Integral rows after relabeling and aggregation | 286 |

Each table entry is an integer. The evaluator checks the digit bounds, the signed offsets and the absence of carries in the packed products. The square calculation uses 34 lanes of 80 bits. After common factors are removed, the mass bound gives 92,400 × 34 × (2²⁹)² < 2⁸⁰. The main proofs are `bulk_correct` and `localCheck_sound` in `U9.Eval`.

! **Finite inequality.** For every representative H, the checked score satisfies F(H) ≤ −38,011,242,656,052,426,746,880.

The 128 batches joined by `Whole.strict_table` check this margin. The proof uses `Whole.ordinary_of_strong` to retain strict negativity, which suffices for transport to every induced nine-set. There is at least one such set. Their score sum is strictly negative, contradicting nonnegativity. This proves Theorem 1.

<!-- page -->
## 11. Reading and reproducing the proof

The numerical search optimized over a family of candidate rows and rounded the resulting weights to integers. The proof uses the rounded integers themselves. A separate exact computation compared the packed inputs with a signed witness and reproduced the local scores. Its largest score equals the upper bound in Section 10. The Lean proof checks the entire inequality without relying on the search or on the output of that separate computation.

### A guide to the formalization

| Mathematical step | Lean source |
| Definition of one successful coloring | RootTheory |
| Order-eight cutoff and accounting | C90Proof, Bridge |
| High degree and two-neighborhood cuts | HighConclusion, EdgePair |
| Optimal cuts and the final case | Optimum, CapSum, TwentyThree |
| Conflict and integer inequalities | MaskPenalty, RoundedSample |
| Transport and sampling | UCovers9, UColor, ULift |
| Integer comparison | URules, UMargin, UBlock0–15 |
| Theorem and independent specification | Universal, SpecClosure, GuardAll |

The public entry point is `SixRoots.universal_six`. It has one graph argument of type `SimpleGraph (Fin 25)` and one premise `G.CliqueFree 3`. An independent guard compares its type to a separate definition using the double sum of ordered monochromatic adjacencies. Symmetry and irreflexivity make this twice L(c).

The release pins Lean 4.33.1 and Mathlib. The build compiles the source modules in order. A further check replays the required declarations into a fresh kernel environment without importing the local proof modules. The replay uses Lean’s kernel again. It is independent of the original elaboration, but is not a second proof assistant. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

### Limits

We have proved existence at a single order. This leaves open whether five references always suffice here. The proof also gives no claim about the minimum number of determining sets or about the optimal computational complexity of finding one. It does not resolve the unrestricted Erdős conjecture.

<!-- page -->
## 12. Context and contributions

Balogh, Clemen and Lidický [3, §2.1] use adjacency classes relative to labeled vertices, including deterministic and probabilistic assignments. The six-position methods in lastguru-net’s restricted-density proofs [5] are direct antecedents. The present eight-vertex calculation adapts this machinery to the threshold of 90 edges.

The order-nine sampling, overlap identities, graph encoding and evaluation methods build on wcwishson’s formal work on ordinary bipartization [6]. The present argument uses different integer weights, handles conflicts with a dropped position, and proves a structural property of the resulting cut. It also adapts Lawrence’s high-degree construction [7]. We make no claim of priority for rooted cuts, for the ordinary bound or for the first appearance of any of these ideas.

The distinction between labeled positions and unlabelled types matters in any such calculation. A withdrawn finite-range argument [8] identified a normalization issue. We cite it for context only. A separate proposed all-orders argument [9] concerns ordinary bipartization. Neither is a premise of this proof.

### Authorship and computation

Jeremy Lawrence is the human researcher and author. He directed the research, set the six-reference question and verification requirements, and supplied mathematical proposals and numerical investigations. OpenAI Codex contributed substantially to discovery, counterexample searches, proof design, Lean formalization, checking and writing. The source history, original contributors and software notices are documented in the release. This is an AI-assisted research manuscript with machine-checked mathematics. No external peer review is claimed.

### References

[1] Erdős Problems. Problem 23, bipartization of triangle-free graphs. <https://www.erdosproblems.com/23>

[2] The Formal Conjectures Authors. Erdős Problem 23, variant n5. <https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/23.lean>

[3] J. Balogh, F. C. Clemen and B. Lidický. Max Cuts in Triangle-free Graphs. EuroComb 2021, §2.1. <https://arxiv.org/abs/2103.14179>

[4] A. A. Razborov. Flag algebras. Journal of Symbolic Logic 72 (2007), 1239–1282. <https://doi.org/10.2178/jsl/1203350785>

[5] lastguru-net. Left to Solve, proofs #269491 and #271492. <https://github.com/lefttosolve2/open-math-agents/pull/269491> <https://github.com/lefttosolve2/open-math-agents/pull/271492>

[6] wcwishson. Left to Solve, order-nine submission #269742. <https://github.com/lefttosolve2/open-math-agents/pull/269742>

[7] J. Lawrence. Left to Solve, parent reduction #193424 and high-degree proof #201354. <https://github.com/lefttosolve2/open-math-agents/pull/193424> <https://github.com/lefttosolve2/open-math-agents/pull/201354>

[8] A. Ferudun. arXiv:2606.28041v2, withdrawal notice, 5 December 2026. <https://arxiv.org/abs/2606.28041v2>

[9] khanukov. Erdős 23, all-orders proof candidate, revision e35fca0. <https://github.com/khanukov/erdos23/tree/e35fca0daf5fc9ab1e289fe36262c73edb27cd15>
