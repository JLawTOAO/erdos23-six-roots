-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Correction
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y U : S} {k : ℕ}

/-- Keep any cheap subset of the neighbors of the first pivot on their
wrong side, excluding the second pivot itself. Both pivots count. -/
theorem Frame.pair (f : Frame G X Y k) {i j : V} (hi : i ∈ X) (hj : j ∈ X)
    (e : G.Adj i j) (s : U ⊆ (nb G X i).erase j)
    (cheap : (∑ x ∈ U, gap G X Y x) ≤ k) :
    7 + gap G X Y i + gap G X Y j + U.card ≤ Y.card := by
  let T : S := {i,j}
  let H := nb G X i ∪ nb G X j
  let C := nb G Y i ∪ nb G Y j
  have ts : T ⊆ X := by simp [T,insert_subset_iff,hi,hj]
  have sn : U ⊆ nb G X i := s.trans (erase_subset _ _)
  have su : U ⊆ H := sn.trans subset_union_left
  have th : T ⊆ H \ U := by
    have ni : i ∉ U := fun a => (G.loopless.irrefl i) (mem_filter.mp (sn a)).2
    have nj : j ∉ U := fun a => (mem_erase.mp (s a)).1 rfl
    have ih : i ∈ H := mem_union_right _ (mem_filter.mpr ⟨hi,e.symm⟩)
    have jh : j ∈ H := mem_union_left _ (mem_filter.mpr ⟨hj,e⟩)
    simp [T,insert_subset_iff,ni,nj,ih,jh]
  have a : 7 ≤ (T ∪ (H \ U) ∪ (Y \ C)).card :=
    f.fixX ts (two G X i j) (two G Y i j) (sn.trans (filter_subset _ _))
      (fun x u y v => f.ind i x (sn u) y (sn v)) cheap su
  rw [union_eq_right.mpr th] at a
  have b := card_union_le (H \ U) (Y \ C)
  have cy : C ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [card_sdiff_of_subset su,card_sdiff_of_subset cy] at b
  have dh : H.card = d G X i + d G X j := card_union_of_disjoint (f.nodup e)
  have dc : C.card = d G Y i + d G Y j := card_union_of_disjoint (f.rev.nodup e)
  have l := card_le_card cy
  have m := card_le_card su
  have u := f.dg hi
  have v := f.dg hj
  omega

theorem Frame.adjacent (f : Frame G X Y k) {i j : V} (hi : i ∈ X) (hj : j ∈ X)
    (e : G.Adj i j) : 7 + gap G X Y i + gap G X Y j ≤ Y.card := by
  simpa using f.pair hi hj e (empty_subset _) (by simp)

theorem Frame.star (f : Frame G X Y k) {i j : V} (hi : i ∈ X) (hj : j ∈ X)
    (e : G.Adj i j) (mx : ∀ z ∈ nb G X i, gap G X Y z ≤ gap G X Y j)
    (wide : Y.card < 6 + d G Y i + gap G X Y j) :
    k < (Y.card - (6 + gap G X Y i + gap G X Y j)) * gap G X Y j := by
  let r := Y.card - (6 + gap G X Y i + gap G X Y j)
  have jh : j ∈ nb G X i := mem_filter.mpr ⟨hj,e⟩
  have a := f.dg hi
  have b := f.adjacent hi hj e
  have fit : r ≤ ((nb G X i).erase j).card := by
    rw [card_erase_of_mem jh]
    change r ≤ d G X i - 1
    omega
  obtain ⟨U,_,s,n⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp : (∅ : S).card ≤ r) fit
  by_contra! low
  have cheap : (∑ z ∈ U, gap G X Y z) ≤ k := by
    calc
      _ ≤ ∑ _z ∈ U, gap G X Y j := sum_le_sum fun z h => mx z (mem_erase.mp (s h)).2
      _ ≤ k := by rw [sum_const,smul_eq_mul,n];exact low
  have w := f.pair hi hj e s cheap
  omega

theorem Frame.pivot (f : Frame G X Y k) {i : V} (hi : i ∈ X)
    (h : 0 < d G X i) :
    ∃ j ∈ X, G.Adj i j ∧ (∀ z ∈ nb G X i, gap G X Y z ≤ gap G X Y j) ∧
      (6 + d G Y i + gap G X Y j ≤ Y.card ∨
       k < (Y.card - (6 + gap G X Y i + gap G X Y j)) * gap G X Y j) := by
  obtain ⟨j,a,b⟩ := exists_max_image (nb G X i) (gap G X Y) (card_pos.mp h)
  obtain ⟨u,v⟩ := mem_filter.mp a
  exact ⟨j,u,v,b,or_iff_not_imp_left.mpr fun z => f.star hi u v b (lt_of_not_ge z)⟩

theorem Frame.localBound (f : Frame G X Y k) {i j : V} (hi : i ∈ X) (hj : j ∈ X)
    (e : G.Adj i j) (cost : ∀ r M : ℕ, r + M + gap G X Y i + 6 = Y.card → r*M ≤ k) :
    6 + d G Y i + gap G X Y j ≤ Y.card := by
  have h : 0 < d G X i := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,e⟩⟩
  obtain ⟨l,hl,a,b,c⟩ := f.pivot hi h
  have z := b j (mem_filter.mpr ⟨hj,e⟩)
  have v := f.adjacent hi hl a
  rcases c with c|c
  · omega
  · exact (not_lt_of_ge (cost _ _ (by omega)) c).elim

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Frame.pair
#print axioms SixRoots.Pivot.Frame.adjacent
#print axioms SixRoots.Pivot.Frame.star
#print axioms SixRoots.Pivot.Frame.pivot
#print axioms SixRoots.Pivot.Frame.localBound
