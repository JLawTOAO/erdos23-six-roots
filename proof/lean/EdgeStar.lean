-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeBalance
import Pool
/-!
Balanced splits at loss allowance three. In the exceptional two-pivot
case with four or more neighbors, all neighbor gaps are exactly two.
-/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y : S}

theorem Case.ct3 (f : Case G X Y 3) (sz : Y.card = 12) {i : V} (hi : i ∈ X) :
    d G Y i ≤ 6 := by
  have a := f.cap11 i
  have b := f.dg hi
  have z := f.limit hi
  by_contra! high
  obtain ⟨j,h⟩ := card_pos.mp (show 0 < d G X i by omega)
  obtain ⟨hj,e⟩ := mem_filter.mp h
  have x := f.smallProduct hi hj e (by omega)
  omega

theorem Case.equalStar3 (f : Case G X Y 3) {i : V} (hi : i ∈ X)
    (bal : 10 + gap G X Y i = Y.card) (wide : 4 ≤ d G X i)
    (pos : ∃ x ∈ nb G X i, 0 < gap G X Y x) :
    ∀ x ∈ nb G X i, gap G X Y x = 2 := by
  obtain ⟨j,hj,e,b,_⟩ := f.pivot hi (by omega)
  have h : j ∈ nb G X i := mem_filter.mpr ⟨hj,e⟩
  have max : gap G X Y j = 2 := by
    obtain ⟨x,u,v⟩ := pos
    have a := b x u
    have m := f.dg hi
    have n := f.adjacent hi hj e
    have t := f.star hi hj e b (by omega)
    have z : gap G X Y j ≤ 3 := by omega
    interval_cases gap G X Y j <;> omega
  intro x hx
  have bound := b x hx
  by_contra! ne
  have xj : x ≠ j := fun w => ne (w.symm ▸ max)
  have fit : 2 ≤ ((nb G X i).erase j).card := by
    rw [card_erase_of_mem h]
    change 2 ≤ d G X i - 1
    omega
  obtain ⟨U,u,s,n⟩ := exists_subsuperset_card_eq
    (show ({x} : S) ⊆ (nb G X i).erase j from
      singleton_subset_iff.mpr (mem_erase.mpr ⟨xj,hx⟩)) (by simp) fit
  have a : x ∈ U := singleton_subset_iff.mp u
  have small : ∀ z ∈ U.erase x, gap G X Y z ≤ 2 := by
    intro z hz
    rw [← max]
    exact b z (mem_erase.mp (s (mem_erase.mp hz).2)).2
  have w := sum_le_sum small
  rw [sum_const,smul_eq_mul,card_erase_of_mem a,n] at w
  have cheap : ∑ z ∈ U, gap G X Y z ≤ 3 := by
    rw [← add_sum_erase _ _ a]
    omega
  have t := f.pair hi hj e s cheap
  omega

theorem Case.highCap3 (f : Case G X Y 3) (sz : Y.card = 12)
    (nr : ¬∃ i ∈ X, Ready G X Y i) {i : V} (hi : i ∈ X) (c : d G Y i = 6) :
    4 ≤ d G X i ∧ 10 ≤ d G univ i ∧
      (d G X i = 4 → ∀ x ∈ nb G X i, gap G X Y x = 2) := by
  have pos : ∃ x ∈ nb G X i, 0 < gap G X Y x := by
    by_contra! no
    exact nr ⟨i,hi,by omega,fun x h => Nat.eq_zero_of_le_zero (no x h)⟩
  have m := f.dg hi
  have b : gap G X Y i ≤ 2 := by
    by_contra! high
    obtain ⟨x,h,t⟩ := pos
    obtain ⟨u,v⟩ := mem_filter.mp h
    have a := f.smallProduct hi u v (by omega)
    omega
  rw [f.total i]
  exact ⟨by omega,by omega,fun r => f.equalStar3 hi (by omega) r.ge pos⟩

theorem Case.toSeven3 (f : Case G X Y 3) (sz : Y.card = 13) {i : V} (hi : i ∈ X) :
    d G Y i ≤ 7 := by
  have a := f.cap11 i
  have b := f.dg hi
  have z := f.limit hi
  by_contra! high
  obtain ⟨j,h⟩ := card_pos.mp (show 0 < d G X i by omega)
  obtain ⟨hj,e⟩ := mem_filter.mp h
  have x := f.smallProduct hi hj e (by omega)
  omega

theorem Case.lowPair3 (f : Case G X Y 3) (sz : Y.card = 13) {i j : V}
    (hi : i ∈ X) (hj : j ∈ X) (e : G.Adj i j)
    (a : 3 ≤ gap G X Y i) (b : 3 ≤ gap G X Y j) : d G Y i ≤ 4 := by
  have t := f.adjacent hi hj e
  obtain ⟨x,hx,w,m,p⟩ := f.pivot hi (card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,e⟩⟩)
  have v := f.adjacent hi hx w
  have u := m j (mem_filter.mpr ⟨hj,e⟩)
  rw [sz,show gap G X Y i = 3 by omega,show gap G X Y x = 3 by omega] at p
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.ct3
#print axioms SixRoots.Pivot.Case.equalStar3
#print axioms SixRoots.Pivot.Case.highCap3
#print axioms SixRoots.Pivot.Case.toSeven3
#print axioms SixRoots.Pivot.Case.lowPair3
