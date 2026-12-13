-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Balance23
/-!
An edge anchor with at most one missing opposite vertex. Internal
incidences on the two stars, outside crossing deficits, and the opposite
side are all charged once.
-/
namespace SixRoots.Pivot
open Finset Greedy Project Side
open scoped Classical
variable {G : Graph} {X Y U : S} {k : ℕ}

theorem inc_cover (G : Graph) (s : U ⊆ X) :
    inc G X X ≤ inc G U U + 2*inc G (X \ U) X := by
  have a := pieces G X s
  have b := pieces G U s
  rw [sym G X U] at b
  have d' : inc G (X \ U) U ≤ inc G (X \ U) X := Greedy.mono (Subset.refl _) s
  omega

theorem starPlane {i j : V}
    (hi : i ∈ X) (hj : j ∈ X) (e : G.Adj i j) :
    d G X i + d G X j ≤ inc G (nb G X i) (nb G X j) + 1 := by
  let A := nb G X i
  let B := nb G X j
  have u : i ∈ B := mem_filter.mpr ⟨hi,e.symm⟩
  have v : j ∈ A := mem_filter.mpr ⟨hj,e⟩
  have one (x : V) (h : x ∈ A.erase j) : 1 ≤ d G B x :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨u,(mem_filter.mp (mem_erase.mp h).2).2.symm⟩⟩
  have b := sum_floor G one
  rw [card_erase_of_mem v,← sum_d] at b
  change A.card + d G X j ≤ inc G A B + 1
  rw [← sum_d,← add_sum_erase _ _ v]
  have eq : d G B j = d G X j := self_row G X j
  omega

theorem Frame.plane (f : Frame G X Y k) (i j : V) :
    inc G (nb G X i) (nb G X j) + inc G (nb G X i) (nb G Y j) +
      inc G (nb G X j) (nb G Y i) + inc G (nb G Y i) (nb G Y j) =
        inc G (nb G univ i) (nb G univ j) := by
  have eq (x : V) : nb G univ x = nb G X x ∪ nb G Y x := by
    unfold nb
    rw [← filter_union,f.all]
  have p (x : V) : Disjoint (nb G X x) (nb G Y x) :=
    f.dis.mono (filter_subset _ _) (filter_subset _ _)
  rw [eq i,eq j,sym G (nb G X j) (nb G Y i)]
  simp only [inc,sum_union (p i),sum_union (p j),sum_add_distrib]
  omega

theorem Case.lastPlane (f : Case G X Y k) {i j : V} (e : G.Adj i j)
    (wide : Y.card ≤ d G Y i + d G Y j + 1) :
    inc G Y Y ≤ 2 * inc G (nb G Y i) (nb G Y j) + 10 := by
  let C := nb G Y i ∪ nb G Y j
  have s : C ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
  have small : (Y \ C).card ≤ 1 := by
    rw [card_sdiff_of_subset s,show C.card = d G Y i + d G Y j from
      card_union_of_disjoint (f.rev.nodup e)]
    omega
  have cap (x : V) (h : x ∈ Y \ C) : d G Y x ≤ 5 := by
    have u := f.rev.stable (mem_sdiff.mp h).1
    have t := f.cap11 x
    omega
  have w := sum_cap G cap
  have a := inc_cover G s
  have b := expand G (f.rev.nodup e)
  rw [to_zero G _ (f.rev.ind i),to_zero G _ (f.rev.ind j)] at b
  change inc G C C = _ at b
  omega

theorem Case.richAnchor (f : Case G X Y k) {i j : V}
    (hi : i ∈ X) (hj : j ∈ X) (e : G.Adj i j)
    (width : 14 ≤ d G univ i + d G univ j)
    (wide : Y.card ≤ d G Y i + d G Y j + 1)
    (cheap : 2*inc G (X \ (nb G X i ∪ nb G X j)) Y + inc G X X ≤ 94) :
    Has G 6 := by
  have side {u v : V} (b : v ∈ X) (edge : G.Adj u v)
      (full : Y.card ≤ d G Y u + d G Y v + 1) :
      inc G (nb G X u) Y + 1 ≤ inc G (nb G X u) (nb G Y v) + d G X u := by
    have p := f.squareSide b edge
    have small : Y.card - (d G Y u + d G Y v) ≤ 1 := by omega
    have z := Nat.mul_le_mul_left (d G X u - 1) small
    have pos : 0 < d G X u := card_pos.mpr ⟨v,mem_filter.mpr ⟨b,edge⟩⟩
    omega
  have a := side hj e wide
  have b := side hi e.symm (by omega)
  have p := f.plane i j
  have r := starPlane hi hj e
  have t := f.lastPlane e wide
  have q := pieces G Y (show nb G X i ∪ nb G X j ⊆ X from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [← sum_d G (nb G X i ∪ nb G X j),sum_union (f.nodup e),sum_d,sum_d] at q
  have g := Greedy.split G f.dis f.all
  exact anchor f.tf e width (by omega)

end SixRoots.Pivot
#print axioms SixRoots.Pivot.inc_cover
#print axioms SixRoots.Pivot.starPlane
#print axioms SixRoots.Pivot.Frame.plane
#print axioms SixRoots.Pivot.Case.lastPlane
#print axioms SixRoots.Pivot.Case.richAnchor
