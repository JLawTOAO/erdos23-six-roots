-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgePair
namespace SixRoots.Pivot
open Finset Greedy Project Side
open scoped Classical
variable {G : Graph}
theorem fill_half (G : Graph) (U X Y : S) (p : Disjoint X Y)
    (q : X ∪ Y ∪ U = univ) (z : Disjoint U (X ∪ Y)) :
    ∃ A B : S, Disjoint A B ∧ A ∪ B = univ ∧ X ⊆ A ∧ Y ⊆ B ∧
      2*(inc G A A + inc G B B) + 2*inc G X Y ≤
        2*G.edgeFinset.card + inc G X X + inc G Y Y := by
  induction U using Finset.induction_on generalizing X Y with
  | empty =>
    rw [union_empty] at q
    have a := Greedy.split G p q
    exact ⟨X,Y,p,q,Subset.refl _,Subset.refl _,by omega⟩
  | @insert x U fresh ih =>
    obtain ⟨hx,hu⟩ := disjoint_insert_left.mp z
    obtain ⟨nx,ny⟩ := not_or.mp (mt mem_union.mpr hx)
    have dx : Disjoint ({x} : S) X := disjoint_singleton_left.mpr nx
    have dy : Disjoint ({x} : S) Y := disjoint_singleton_left.mpr ny
    have du : Disjoint U ({x} : S) := disjoint_singleton_right.mpr fresh
    have add (W : S) (h : Disjoint ({x} : S) W) :
        inc G ({x} ∪ W) ({x} ∪ W) = inc G W W + 2*d G W x := by
      rw [expand G h,← sum_d G {x} W,sum_singleton]
      simp [inc]
    have all : {x} ∪ (X ∪ Y) ∪ U = univ := by
      rw [union_comm ({x} : S),union_assoc,singleton_union]
      exact q
    have crossL : inc G ({x} ∪ X) Y = d G Y x + inc G X Y := by
      rw [← sum_d,sum_union dx,sum_singleton,sum_d]
    have crossR : inc G X ({x} ∪ Y) = d G X x + inc G X Y := by
      rw [sym,← sum_d,sum_union dy,sum_singleton,sum_d,sym G Y X]
    by_cases b : d G X x ≤ d G Y x
    · have h : ({x} : S) ∪ X ∪ Y = {x} ∪ (X ∪ Y) := union_assoc _ _ _
      obtain ⟨A,B,u,v,s,t,c⟩ := ih ({x} ∪ X) Y
        (disjoint_union_left.mpr ⟨dy,p⟩) (by rw [h,all])
        (by rw [h]; exact disjoint_union_right.mpr ⟨du,hu⟩)
      refine ⟨A,B,u,v,Subset.trans subset_union_right s,t,?_⟩
      rw [add X dx,crossL] at c
      omega
    · have h : X ∪ ({x} ∪ Y) = {x} ∪ (X ∪ Y) := union_left_comm _ _ _
      obtain ⟨A,B,u,v,s,t,c⟩ := ih X ({x} ∪ Y)
        (disjoint_union_right.mpr ⟨dx.symm,p⟩) (by rw [h,all])
        (by rw [h]; exact disjoint_union_right.mpr ⟨du,hu⟩)
      refine ⟨A,B,u,v,s,Subset.trans subset_union_right t,?_⟩
      rw [add Y dy,crossR] at c
      omega

theorem anchor_budget (tf : G.CliqueFree 3) {i j : V} (e : G.Adj i j)
    {k : ℕ} (lim : k + 1 ≤ 25) (width : 24 ≤ d G univ i + d G univ j + 2*k)
    (budget : G.edgeFinset.card ≤ inc G (nb G univ i) (nb G univ j) + 51) :
    Has G (k+1) := by
  let X := nb G univ i
  let Y := nb G univ j
  have p : Disjoint X Y := by
    apply disjoint_left.mpr
    intro x a b
    exact tf {i,j,x} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨e,(mem_filter.mp a).2,(mem_filter.mp b).2⟩)
  have zero (v : V) : inc G (nb G univ v) (nb G univ v) = 0 := by
    refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
    have ab : ¬G.Adj a b := fun edge => tf {v,a,b}
      (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2,edge⟩)
    exact if_neg ab
  obtain ⟨A,B,u,v,s,t,c⟩ := fill_half G (univ \ (X ∪ Y)) X Y p
    (union_sdiff_of_subset (subset_univ _))
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h')
  have loss : inc G A A + inc G B B ≤ 50 := by
    unfold X Y at c
    rw [zero i,zero j] at c
    have ax := Pair.sizeE G A
    have ay := Pair.sizeE G B
    omega
  have sz : A.card + B.card = 25 := by
    rw [← card_union_of_disjoint u,v,card_univ,Fintype.card_fin]
  by_cases h : A.card ≤ d G univ i + k
  · exact edge_read u v loss s lim h
  · exact edge_read u.symm ((union_comm _ _).trans v) (by omega) t lim (by omega)

theorem anchor (tf : G.CliqueFree 3) {i j : V} (e : G.Adj i j)
    (wide : 14 ≤ d G univ i + d G univ j)
    (budget : G.edgeFinset.card ≤ inc G (nb G univ i) (nb G univ j) + 51) :
    Has G 6 :=
  anchor_budget tf e (k:=5) (by decide) (by omega) budget
end SixRoots.Pivot
#print axioms SixRoots.Pivot.fill_half
#print axioms SixRoots.Pivot.anchor_budget
#print axioms SixRoots.Pivot.anchor
