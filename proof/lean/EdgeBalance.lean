-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeBounds
/-!
six-reference. At a putative 14 versus 11 split the zero-gap vertices with
five crossing neighbors are independent, since they have degree ten.
Shifting them simultaneously bounds their number by three.
-/
namespace SixRoots.Pivot
open Finset Greedy Project Side
open scoped Classical
variable {G : Graph} {X Y U : S}

theorem Case.zeros3 (f : Case G X Y 3) (s : U ⊆ X) (ind : Free G U)
    (zeros : ∀ i ∈ U, gap G X Y i = 0) : U.card + 11 ≤ X.card := by
  have b := (f.swap s ind zeros).turn.eleven3
  rw [card_sdiff_of_subset s] at b
  omega

theorem Case.bulk3 (f : Case G X Y 3) (sz : Y.card = 11) :
    ∃ P : S, P ⊆ X ∧ 10 ≤ P.card ∧ Free G P ∧ ∀ i ∈ P, Ready G X Y i := by
  let Z := X.filter (fun i => d G Y i = 5 ∧ gap G X Y i = 0)
  let D := X.filter (fun i => d G Y i < 5)
  have sub : Z ⊆ X := filter_subset _ _
  have zero (i : V) (hi : i ∈ Z) : gap G X Y i = 0 := (mem_filter.mp hi).2.2
  have high (i : V) (hi : i ∈ Z) : d G X i + d G Y i = 10 := by
    have u := (mem_filter.mp hi).2
    have w := f.dg (sub hi)
    omega
  have ind : Free G Z := by
    intro i hi j hj e
    have t := f.cap19 e
    have a := high i hi
    have b := high j hj
    omega
  have tiny := f.zeros3 sub ind zero
  have low : D.card ≤ 1 := f.most3 sz
  let P := X \ (Z ∪ D)
  have large : 10 ≤ P.card := by
    have under : Z ∪ D ⊆ X := union_subset sub (filter_subset _ _)
    have c := card_union_le Z D
    have h := f.size
    unfold P
    rw [card_sdiff_of_subset under]
    omega
  have spec (i : V) (hi : i ∈ P) : 0 < gap G X Y i ∧ Ready G X Y i := by
    obtain ⟨x,r⟩ := mem_sdiff.mp hi
    have five : d G Y i = 5 := le_antisymm (f.five3 sz x)
      (le_of_not_gt fun h => r (mem_union_right _ (mem_filter.mpr ⟨x,h⟩)))
    have pos : 0 < gap G X Y i := Nat.pos_of_ne_zero fun h =>
      r (mem_union_left _ (mem_filter.mpr ⟨x,five,h⟩))
    exact ⟨pos,f.ready3 sz x five pos⟩
  refine ⟨P,sdiff_subset,large,?_,fun i hi => (spec i hi).2⟩
  intro i hi j hj e
  have a := (spec i hi).2.2 j (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,e⟩)
  have b := (spec j hj).1
  omega

theorem Case.not11three (f : Case G X Y 3) (sz : Y.card = 11) : False := by
  obtain ⟨P,sub,large,ind,ready⟩ := f.bulk3 sz
  have side : X.card = 14 := by have t := f.size; omega
  have high (y : V) (hy : y ∈ Y) : 4 ≤ gap G Y X y := by
    by_contra! low
    have hit : P ⊆ nb G X y := by
      intro i h
      refine mem_filter.mpr ⟨sub h,?_⟩
      by_contra miss
      have a := f.cover (sub h) (ready i h) hy fun t => miss t.symm
      omega
    have n : P.card ≤ d G X y := card_le_card hit
    have e := f.rev.dg hy
    have b := f.cap11 y
    omega
  have noY : Free G Y := by
    intro i hi j hj edge
    have a := high i hi
    have b := high j hj
    have c := f.rev.adjacent hi hj edge
    omega
  have cheap : inc G (X \ P) X ≤ 20 := by
    have bound : ∀ i ∈ X \ P, d G X i ≤ 5 :=
      fun i h => (f.stable (mem_sdiff.mp h).1).trans (f.five3 sz (mem_sdiff.mp h).1)
    have c := sum_le_sum bound
    rw [sum_d,sum_const,smul_eq_mul,card_sdiff_of_subset sub] at c
    omega
  have upper : inc G X X ≤ 40 := by
    have p : Disjoint (X \ P) P := disjoint_left.mpr fun _ h e => (mem_sdiff.mp h).2 e
    have t := expand G p
    have e : inc G (X \ P) (X \ P ∪ P) = inc G (X \ P) (X \ P) + inc G (X \ P) P := by
      simp only [inc,sum_union p,sum_add_distrib]
    rw [sdiff_union_of_subset sub,to_zero G P ind] at t
    rw [sdiff_union_of_subset sub] at e
    omega
  have crossed := sum_le_sum (s:=X) (fun _ h => f.five3 sz h)
  rw [sum_d,sum_const,smul_eq_mul,side] at crossed
  have loss := f.opt
  rw [to_zero G Y noY] at loss
  have e := f.cross
  have m := f.many
  omega

theorem Case.balanced3 (f : Case G X Y 3) : 12 ≤ Y.card ∧ Y.card ≤ 13 := by
  have a := f.size
  have b := f.eleven3
  have c := f.turn.eleven3
  have e : Y.card ≠ 11 := f.not11three
  have h : X.card ≠ 11 := f.turn.not11three
  omega

theorem Case.tight3 (f : Case G X Y 3) (s : U ⊆ X) (ind : Free G U)
    (zeros : ∀ i ∈ U, gap G X Y i = 0) : U.card + 12 ≤ X.card := by
  have b := (f.swap s ind zeros).turn.balanced3.1
  rw [card_sdiff_of_subset s] at b
  omega

theorem Case.strict3 (f : Case G X Y 3) (sz : X.card = 12) {i : V} (h : i ∈ X) :
    0 < gap G X Y i := by
  apply Nat.pos_of_ne_zero
  intro z
  have b := f.tight3 (singleton_subset_iff.mpr h) (by simp [Free]) (by simpa using z)
  rw [card_singleton] at b
  omega

theorem Case.zero_adj3 (f : Case G X Y 3) {i j : V} (hi : i ∈ X) (hj : j ∈ X)
    (zi : gap G X Y i = 0) (zj : gap G X Y j = 0) (ne : i ≠ j) : G.Adj i j := by
  by_contra missing
  have sub : ({i,j} : S) ⊆ X := by simp [insert_subset_iff,hi,hj]
  have free : Free G {i,j} := by
    simp [Free,missing,show ¬G.Adj j i from fun e => missing e.symm]
  have z := f.tight3 sub free (by simp [zi,zj])
  rw [card_pair ne] at z
  have l := f.turn.balanced3
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.zeros3
#print axioms SixRoots.Pivot.Case.bulk3
#print axioms SixRoots.Pivot.Case.not11three
#print axioms SixRoots.Pivot.Case.balanced3
#print axioms SixRoots.Pivot.Case.tight3
#print axioms SixRoots.Pivot.Case.strict3
#print axioms SixRoots.Pivot.Case.zero_adj3
