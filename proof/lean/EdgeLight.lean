-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeDense
/-!
When the size-thirteen side takes more than sixteen loss units, the
size-twelve side has no crossing degree seven. Its total deficit from
crossing degree six is at most three. Any two internal degrees sum to
at most six, even when the vertices are adjacent.
-/
namespace SixRoots.Pivot
open Finset Greedy Project Side
open scoped Classical
variable {G : Graph} {X Y U : S}

theorem Case.activeSeven3 (f : Case G X Y 3) (sx : X.card = 12) (sy : Y.card = 13)
    (many : 25 ≤ inc G Y Y) {i : V} (hi : i ∈ X) (at7 : d G Y i = 7) :
    d G X i = 4 ∧ ∀ x ∈ nb G X i, gap G X Y x = 2 := by
  have pos : 0 < d G X i := Nat.pos_of_ne_zero fun e =>
    (not_le_of_gt (show 6 < d G Y i by omega)) (f.noPureSeven3 sx sy many hi e)
  obtain ⟨j,h⟩ := card_pos.mp pos
  obtain ⟨a,b⟩ := mem_filter.mp h
  have u := f.strict3 sx a
  have z := f.cap11 i
  have w := f.dg hi
  have l : gap G X Y i ≤ 3 := by
    by_contra! high
    have v := f.smallProduct hi a b (by omega)
    omega
  exact ⟨by omega,f.equalStar3 hi (by omega) (by omega) ⟨j,h,u⟩⟩

theorem Case.lightCap3 (f : Case G X Y 3) (sx : X.card = 12) (sy : Y.card = 13)
    (many : 33 ≤ inc G Y Y) {i : V} (hi : i ∈ X) : d G Y i ≤ 6 := by
  by_contra! high
  have t := f.toSeven3 sy hi
  obtain ⟨four,star⟩ := f.activeSeven3 sx sy (by omega) hi (by omega)
  let H := nb G X i
  have sub : H ⊆ X := filter_subset _ _
  have n : H.card = 4 := four
  have low := insideFree G sub (f.ind i)
  have h : ∀ x ∈ H, d G Y x = d G X x + 2 := by
    intro x hx
    have a := f.dg (sub hx)
    have b := star x hx
    omega
  have e := sum_congr (s₁:=H) (s₂:=H) rfl h
  rw [sum_d,sum_add_distrib,sum_d,sum_const,smul_eq_mul,n] at e
  have cap : ∀ x ∈ X \ H, 4*d G Y x ≤ 24 + d G X x := by
    intro x hx
    have a := (mem_sdiff.mp hx).1
    have b := f.toSeven3 sy a
    by_cases w : d G Y x = 7
    · have z := (f.activeSeven3 sx sy (by omega) a w).1
      omega
    omega
  have top := sum_le_sum cap
  rw [← mul_sum,sum_d,sum_add_distrib,sum_const,smul_eq_mul,
    card_sdiff_of_subset sub,n,sx,sum_d] at top
  have c := f.high
  rw [pieces G Y sub] at c
  have u := pieces G X sub
  have v := f.opt
  have w := f.loss
  omega

theorem Case.surplus3 (f : Case G X Y 3) (sx : X.card = 12)
    (cap : ∀ i ∈ X, d G Y i ≤ 6) (s : U ⊆ X) :
    U.card * 6 ≤ inc G U Y + 3 := by
  have q := sum_cap G (X:=X \ U) (fun i h => cap i (mem_sdiff.mp h).1)
  rw [card_sdiff_of_subset s] at q
  have e := f.high
  rw [pieces G Y s] at e
  have v := card_le_card s
  omega

theorem edge_pair_inc (G : Graph) (X : S) {i j : V} (ne : i ≠ j) :
    inc G {i,j} X = d G X i + d G X j := by
  rw [← sum_d,sum_insert (by simpa using ne),sum_singleton]

theorem lightPair (few : inc G X X ≤ 11) {i j : V} (hi : i ∈ X) (hj : j ∈ X)
    (ne : i ≠ j) : d G X i + d G X j ≤ 6 := by
  let A : S := {i,j}
  have s : A ⊆ X := by simp [A,insert_subset_iff,hi,hj]
  have p : inc G A A ≤ 2 := by
    have a : nb G A i ⊆ {j} := by
      intro x hx
      obtain ⟨h,e⟩ := mem_filter.mp hx
      exact (mem_insert.mp h).resolve_left e.ne.symm
    have b : nb G A j ⊆ {i} := by
      intro x hx
      obtain ⟨h,e⟩ := mem_filter.mp hx
      exact mem_singleton.mpr ((mem_insert.mp h).resolve_right
        (fun t => e.ne.symm (mem_singleton.mp t)))
    have c := card_le_card a
    have d' := card_le_card b
    rw [card_singleton] at c d'
    have l : inc G A A = d G A i + d G A j := edge_pair_inc G A ne
    unfold d at l
    omega
  have a := pieces G X s
  have b := pieces G A s
  rw [sym G X A] at b
  have m : inc G (X \ A) A ≤ inc G (X \ A) X := Greedy.mono (Subset.refl _) s
  have l : inc G A X = d G X i + d G X j := edge_pair_inc G X ne
  omega

theorem Case.plusPair3 (f : Case G X Y 3) (sx : X.card = 12)
    (cap : ∀ i ∈ X, d G Y i ≤ 6) {i j : V} (hi : i ∈ X) (hj : j ∈ X)
    (ne : i ≠ j) : 9 ≤ d G Y i + d G Y j := by
  have s : ({i,j} : S) ⊆ X := by simp [insert_subset_iff,hi,hj]
  have e := f.surplus3 sx cap s
  rw [card_pair ne,edge_pair_inc G Y ne] at e
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.activeSeven3
#print axioms SixRoots.Pivot.Case.lightCap3
#print axioms SixRoots.Pivot.Case.surplus3
#print axioms SixRoots.Pivot.edge_pair_inc
#print axioms SixRoots.Pivot.lightPair
#print axioms SixRoots.Pivot.Case.plusPair3
