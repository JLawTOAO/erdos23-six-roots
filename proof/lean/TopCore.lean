-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import PairSupport
/-!
Six-root research for Jeremy Lawrence, 13 December 2026.
An edge with both gaps equal to three lies in an isolated region.
Here internal incidence counts both directions.
-/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y P Q : S}

noncomputable def threeZone (G : Graph) (X Y : S) : S :=
  X.filter fun i => gap G X Y i = 3 ∧
    ∃ j ∈ X, G.Adj i j ∧ gap G X Y j = 3

theorem Case.zoneClosed (f : Case G X Y 2) (sy : Y.card = 13)
    {i : V} (hi : i ∈ threeZone G X Y) :
    nb G X i ⊆ threeZone G X Y := by
  obtain ⟨ix,ig,j,jx,ij,jg⟩ := mem_filter.mp hi
  intro v hv
  obtain ⟨vx,iv⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨vx,?_,i,ix,iv.symm,ig⟩
  by_cases eq : v = j
  · exact eq.symm ▸ jg
  have m := f.adjacent ix vx iv
  by_contra! ne
  have r := f.pair ix jx ij
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨eq,hv⟩))
    (by rw [sum_singleton]; omega)
  rw [card_singleton] at r
  omega

theorem Case.zoneExterior (f : Case G X Y 2) (sy : Y.card = 13)
    {i : V} (hi : i ∈ X \ threeZone G X Y) :
    nb G X i ⊆ X \ threeZone G X Y := by
  intro v hv
  obtain ⟨vx,iv⟩ := mem_filter.mp hv
  exact mem_sdiff.mpr ⟨vx,fun e => (mem_sdiff.mp hi).2
    (f.zoneClosed sy e (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,iv.symm⟩))⟩

theorem closedIncidence (G : Graph) (s : Q ⊆ X) (closed : ∀ i ∈ Q, nb G X i ⊆ Q) :
    inc G Q X = inc G Q Q := by
  rw [← sum_d,← sum_d]
  apply sum_congr rfl
  intro i hi
  exact congrArg card (Subset.antisymm
    (show nb G X i ⊆ nb G Q i from fun _ h => mem_filter.mpr ⟨closed i hi h,(mem_filter.mp h).2⟩)
    (filter_subset_filter _ s))

theorem topDegree (G : Graph) {i : V} (hi : i ∈ Q) : d G Q i + 1 ≤ Q.card := by
  have b : nb G Q i ⊆ Q.erase i := subset_erase.mpr
    ⟨filter_subset _ _,fun h => G.loopless.irrefl i (mem_filter.mp h).2⟩
  have a := card_le_card b
  rw [card_erase_of_mem hi] at a
  have c := card_pos.mpr ⟨i,hi⟩
  unfold d
  omega

theorem Case.zoneShort (f : Case G X Y 2) (s : Q ⊆ X) :
    inc G Q Q ≤ Q.card * (Q.card-2) ∨ inc G Q Q ≤ 2*(Q.card-1) := by
  by_cases b : ∀ i ∈ Q, d G Q i ≤ Q.card-2
  · exact Or.inl (sum_cap G b)
  push Not at b
  obtain ⟨i,hi,w⟩ := b
  let N := nb G Q i
  have sub : N ⊆ Q := filter_subset _ _
  have v : N.card = d G Q i := rfl
  have sm := topDegree G hi
  have a : Q \ N = {i} := by
    have e : ({i}:S) ⊆ Q \ N := singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨hi,fun h => G.loopless.irrefl i (mem_filter.mp h).2⟩)
    symm
    apply eq_of_subset_of_card_le e
    rw [card_sdiff_of_subset sub,card_singleton]
    omega
  have free : Free G N := fun x hx y hy => f.ind i x
    (filter_subset_filter _ s hx) y (filter_subset_filter _ s hy)
  have z := outsideFree G (show Q \ N ⊆ Q from sdiff_subset)
    (by rw [Finset.sdiff_sdiff_eq_self sub]; exact free)
  rw [a,← sum_d G {i} Q,sum_singleton] at z
  exact Or.inr (by omega)

theorem pairIncident (G : Graph) {i j : V} (hi : i ∈ P) (hj : j ∈ P) (ne : i ≠ j) :
    2*(d G P i + d G P j) ≤ inc G P P + 2 := by
  let A : S := {i,j}
  have s : A ⊆ P := by simp [A,insert_subset_iff,hi,hj]
  have m : inc G A A ≤ 2 := by
    have t := sum_cap G (X:=A) (Y:=A) (m:=1) (by
      intro x hx
      have b := topDegree G hx
      have e : A.card = 2 := card_pair ne
      omega)
    rw [show A.card = 2 by exact card_pair ne] at t
    omega
  have a := pieces G P s
  have b := pieces G A s
  rw [sym G P A] at b
  have y : inc G (P \ A) A ≤ inc G (P \ A) P := Greedy.mono (Subset.refl _) s
  have l : inc G A P = d G P i + d G P j := edge_pair_inc G P ne
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.zoneClosed
#print axioms SixRoots.Pivot.Case.zoneExterior
#print axioms SixRoots.Pivot.closedIncidence
#print axioms SixRoots.Pivot.topDegree
#print axioms SixRoots.Pivot.Case.zoneShort
#print axioms SixRoots.Pivot.pairIncident
