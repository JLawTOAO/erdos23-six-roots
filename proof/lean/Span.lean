-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import TwentyTwo
/-! A pairwise OR bound packaged as an incidence bound on an entire
subset of an optimal side. No enumeration of the opposite graph. -/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y U L : S} {k : ℕ}

theorem Frame.span (f : Frame G X Y k)
    (ind : Free G L) (allow : (∑ z ∈ L, gap G X Y z) ≤ k)
    (s : U ⊆ X) (touch : ∀ i ∈ U, nb G X i ⊆ L)
    {m : ℕ} (cap : ∀ y ∈ Y, d G X y ≤ m) {i : V} (hi : i ∈ U) :
    inc G U Y ≤ d G Y i * m + (U.card-1)*(Y.card - 5 - d G Y i) := by
  let C := nb G Y i
  have sub : C ⊆ Y := filter_subset _ _
  have first : inc G C U ≤ d G Y i * m :=
    (Greedy.mono (G:=G) (Subset.refl C) s).trans
      (sum_cap G (X:=C) (Y:=X) (fun y v => cap y (sub v)))
  have second : inc G (U.erase i) (Y \ C) ≤ (U.erase i).card*(Y.card-5-d G Y i) := by
    apply sum_cap
    intro j hj
    have v := (mem_erase.mp hj).2
    have z := f.unionBound ind allow (s hi) (s v) (touch i hi) (touch j v)
    rw [← diff_d] at z
    change d G (Y \ nb G Y i) j ≤ _
    omega
  have zero : d G (Y \ C) i = 0 := by
    have v := diff_d G Y i i
    rw [union_idempotent] at v
    change d G Y i + d G (Y \ C) i = d G Y i at v
    omega
  have split : inc G (Y \ C) U = inc G (U.erase i) (Y \ C) := by
    rw [sym,← sum_d,← sum_d,← add_sum_erase _ _ hi,zero,zero_add]
  rw [card_erase_of_mem hi] at second
  rw [sym,pieces G U sub,split]
  omega

theorem Case.eightCap (f : Case G X Y 2) (sx : X.card = 14)
    (high : ∀ y ∈ Y, 3 ≤ gap G Y X y)
    {y : V} (hy : y ∈ Y) (large : 7 ≤ d G X y) (cond : d G Y y ≤ 2 ∨ 8 ≤ d G X y) :
    d G Y y = 0 ∧ d G X y ≤ 8 := by
  have m := f.turn.cap11 y
  have dg := f.rev.dg hy
  have l := f.rev.limit hy
  by_cases h : d G Y y = 0
  · omega
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨a,b⟩ := mem_filter.mp hz
  have v := high z a
  have w := high y hy
  by_cases n : 5 ≤ gap G Y X y
  · have u := f.rev.smallProduct hy a b (by omega)
    omega
  have u := f.rev.adjacent hy a b
  omega
end SixRoots.Pivot
#print axioms SixRoots.Pivot.Frame.span
#print axioms SixRoots.Pivot.Case.eightCap
