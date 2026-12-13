-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeSquare
/-!
At allowance two, the internal four-cycle found in EdgeSquare makes a
pair of adjacent neighborhood anchors cheap enough. Hence every positive
five-crossing row of a failing cut is ready for a cap shift.
-/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y : S}

theorem Case.oddHas2 (f : Case G X Y 2) (sz : Y.card = 11)
    (ne : (oddRows G X Y).Nonempty) : Has G 6 := by
  obtain ⟨i,hi,j,hj,e,count⟩ := f.oddSquare sz ne
  have u := (mem_filter.mp hi).1
  have v := (mem_filter.mp hj).1
  have ci : d G Y i = 5 := (mem_filter.mp hi).2.1
  have cj : d G Y j = 5 := (mem_filter.mp hj).2.1
  have di := (f.oddShape sz hi).2.1
  have dj := (f.oddShape sz hj).2.1
  apply anchor f.tf e
  · rw [f.total i,f.total j]
    omega
  have a := f.squareSide v e
  have b := f.squareSide u e.symm
  rw [di,sz,ci,cj] at a
  rw [dj,sz,ci,cj] at b
  have w := f.squareLower i j
  have s : nb G X i ∪ nb G X j ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
  have n : (nb G X i ∪ nb G X j).card = 8 := by
    rw [card_union_of_disjoint (f.nodup e)]
    change d G X i + d G X j = 8
    omega
  have p := f.fiveReserve sz s
  rw [n,← sum_d G (nb G X i ∪ nb G X j),sum_union (f.nodup e),sum_d,sum_d] at p
  have cost := f.cross
  have low := f.loss
  omega

theorem Case.ordinary2 (f : Case G X Y 2) (bad : ¬Has G 6) (beta : Seven.beta G = 23)
    (sz : Y.card = 11) {i : V} (hi : i ∈ X) :
    d G Y i ≤ 5 ∧ (d G Y i = 5 → 0 < gap G X Y i → Ready G X Y i) := by
  have _floor : 68 ≤ inc G X Y := by
    have a := f.cross
    have b := f.many
    omega
  refine ⟨f.five2 sz hi,fun c pos => ?_⟩
  by_contra no
  exact bad (f.oddHas2 sz ⟨i,mem_filter.mpr ⟨hi,c,pos,no⟩⟩)

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.oddHas2
#print axioms SixRoots.Pivot.Case.ordinary2
