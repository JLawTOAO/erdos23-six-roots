-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeCluster
/-!
Four-cycle incidence in an exceptional cluster. With three exceptional
neighbors at a vertex i, ten length-two walks compete for nine endpoints.
A repeat yields a heavy edge between the two exceptional neighborhoods.
-/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y : S} {k : ℕ}

theorem self_row (G : Graph) (X : S) (i : V) : d G (nb G X i) i = d G X i := by
  simp [d,nb,filter_filter]

theorem Case.oddRepeat (f : Case G X Y 2) (sz : Y.card = 11)
    {i : V} (row : i ∈ oddRows G X Y) :
    ∃ w ∈ X \ nb G X i, w ≠ i ∧ 2 ≤ d G (nb G X i) w := by
  let H := nb G X i
  have hi := (mem_filter.mp row).1
  have a := f.oddShape sz row
  have n : H.card = 4 := a.2.1
  have s : H ⊆ X := filter_subset _ _
  have h (x : V) (hx : x ∈ H) : d G X x + 1 = d G Y x := by
    have t := f.dg (s hx)
    rw [a.2.2 x hx] at t
    exact t
  have m := sum_congr (s₁:=H) (s₂:=H) rfl h
  rw [sum_add_distrib,sum_d,sum_d,sum_const,smul_eq_mul,n] at m
  have u := f.fiveReserve sz s
  have b := f.high
  have low : 14 ≤ inc G H X := by omega
  have w : i ∈ X \ H := mem_sdiff.mpr ⟨hi,fun r => G.loopless.irrefl _ (mem_filter.mp r).2⟩
  have r := pieces G H s
  rw [sym G X H,to_zero G H (f.ind i)] at r
  by_contra! no
  have t : ∀ x ∈ (X \ H).erase i, d G H x ≤ 1 := fun x hx =>
    Nat.le_of_lt_succ (no x (mem_erase.mp hx).2 (mem_erase.mp hx).1)
  have v := sum_cap G t
  rw [card_erase_of_mem w,card_sdiff_of_subset s,n] at v
  rw [← sum_d G (X \ H) H,← add_sum_erase _ _ w,sum_d] at r
  have eq : d G H i = 4 := (self_row G X i).trans a.2.1
  have z := f.size
  omega

theorem Case.oddSquare (f : Case G X Y 2) (sz : Y.card = 11)
    (ne : (oddRows G X Y).Nonempty) :
    ∃ i ∈ oddRows G X Y, ∃ j ∈ oddRows G X Y, G.Adj i j ∧
      8 ≤ inc G (nb G X i) (nb G X j) := by
  obtain ⟨i,hi,big⟩ := f.oddThree sz ne
  obtain ⟨w,hw,diff,count⟩ := f.oddRepeat sz hi
  let H := nb G X i
  let F := oddRows G X Y
  have ni : H.card = 4 := (f.oddShape sz hi).2.1
  obtain ⟨j,hj,v⟩ : ∃ j ∈ nb G F i, j ∈ nb G H w := by
    by_contra! no
    have p : Disjoint (nb G F i) (nb G H w) := disjoint_left.mpr no
    have s : nb G F i ⊆ H := filter_subset_filter _ (filter_subset _ _)
    have a := card_le_card (union_subset s (show nb G H w ⊆ H from filter_subset _ _))
    rw [card_union_of_disjoint p,ni] at a
    change d G F i + d G H w ≤ 4 at a
    change 3 ≤ d G F i at big
    change 2 ≤ d G H w at count
    omega
  obtain ⟨jF,e⟩ := mem_filter.mp hj
  refine ⟨i,hi,j,jF,e,?_⟩
  let K := nb G X j
  have nj : K.card = 4 := (f.oddShape sz jF).2.1
  have u : i ∈ K := mem_filter.mpr ⟨(mem_filter.mp hi).1,e.symm⟩
  have x : w ∈ K.erase i :=
    mem_erase.mpr ⟨diff,mem_filter.mpr ⟨(mem_sdiff.mp hw).1,(mem_filter.mp v).2.symm⟩⟩
  have low (z : V) (hz : z ∈ K.erase i) : 1 ≤ d G H z := by
    have t := (mem_erase.mp hz).2
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨(mem_filter.mp v).1,(mem_filter.mp t).2.symm⟩⟩
  have t : (∑ _z ∈ K.erase i, 1) < ∑ z ∈ K.erase i, d G H z :=
    sum_lt_sum low ⟨w,x,count⟩
  rw [sum_const,smul_eq_mul,card_erase_of_mem u,nj] at t
  change 8 ≤ inc G H K
  rw [sym,← sum_d,← add_sum_erase _ _ u]
  have eq : d G H i = 4 := (self_row G X i).trans ni
  omega

theorem Frame.squareLower (f : Frame G X Y k) (i j : V) :
    inc G (nb G X i) (nb G X j) + inc G (nb G X i) (nb G Y j) +
      inc G (nb G X j) (nb G Y i) ≤ inc G (nb G univ i) (nb G univ j) := by
  have eq (x : V) : nb G univ x = nb G X x ∪ nb G Y x := by
    unfold nb
    rw [← filter_union,f.all]
  have p (x : V) : Disjoint (nb G X x) (nb G Y x) :=
    f.dis.mono (filter_subset _ _) (filter_subset _ _)
  rw [eq i,eq j,sym G (nb G X j) (nb G Y i)]
  simp only [inc,sum_union (p i),sum_union (p j),sum_add_distrib]
  omega

theorem Frame.squareSide (f : Frame G X Y k) {i j : V}
    (hj : j ∈ X) (e : G.Adj i j) :
    inc G (nb G X i) Y ≤ inc G (nb G X i) (nb G Y j) +
      (d G X i - 1) * (Y.card - (d G Y i + d G Y j)) := by
  let H := nb G X i
  let C := Y \ nb G Y i
  let B := nb G Y j
  have s : B ⊆ C := f.outside e
  have lim (x : V) (h : x ∈ H.erase j) :
      d G Y x ≤ d G B x + (Y.card - (d G Y i + d G Y j)) := by
    have b := (mem_erase.mp h).2
    have u : nb G Y x ⊆ C := f.outside (mem_filter.mp b).2
    have eq : nb G C x = nb G Y x :=
      Subset.antisymm (filter_subset_filter _ sdiff_subset)
        (fun _ t => mem_filter.mpr ⟨u t,(mem_filter.mp t).2⟩)
    have v := minus G x s
    have m : d G (C \ B) x ≤ (C \ B).card := card_le_card (filter_subset _ _)
    rw [card_sdiff_of_subset s,show C.card = Y.card - d G Y i from
      card_sdiff_of_subset (show nb G Y i ⊆ Y from filter_subset _ _)] at m
    have r : d G C x = d G Y x := congrArg card eq
    change d G (C \ B) x ≤ Y.card - d G Y i - d G Y j at m
    omega
  have w : j ∈ H := mem_filter.mpr ⟨hj,e⟩
  have l := sum_le_sum lim
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem w] at l
  change inc G H Y ≤ inc G H B + (H.card - 1) * _
  rw [← sum_d,← sum_d,← add_sum_erase _ _ w,← add_sum_erase _ (d G B) w]
  have r : d G B j = d G Y j := self_row G Y j
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.self_row
#print axioms SixRoots.Pivot.Case.oddRepeat
#print axioms SixRoots.Pivot.Case.oddSquare
#print axioms SixRoots.Pivot.Frame.squareLower
#print axioms SixRoots.Pivot.Frame.squareSide
