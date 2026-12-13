-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Optimum
/-!
six-reference, Jeremy Lawrence's six-reference investigation.
Greedily extend two disjoint precolored sets. For adjacent centers only
one center and the smaller class of added vertices are needed as references.
-/ 
namespace SixRoots.Pivot
open Finset Greedy Project Side
open scoped Classical
variable {G : Graph}

theorem edge_fill (G : Graph) (U X Y : S) (p : Disjoint X Y)
    (q : X ∪ Y ∪ U = univ) (z : Disjoint U (X ∪ Y)) :
    ∃ A B : S, Disjoint A B ∧ A ∪ B = univ ∧ X ⊆ A ∧ Y ⊆ B ∧
      inc G A A + inc G B B ≤
        inc G X X + inc G Y Y + 2 * ∑ x ∈ U, d G univ x / 2 := by
  induction U using Finset.induction_on generalizing X Y with
  | empty =>
    rw [union_empty] at q
    exact ⟨X,Y,p,q,Subset.refl _,Subset.refl _,by simp⟩
  | @insert x U fresh ih =>
    obtain ⟨hx,hu⟩ := disjoint_insert_left.mp z
    obtain ⟨nx,ny⟩ := not_or.mp (mt mem_union.mpr hx)
    have dx : Disjoint ({x} : S) X := disjoint_singleton_left.mpr nx
    have dy : Disjoint ({x} : S) Y := disjoint_singleton_left.mpr ny
    have du : Disjoint U ({x} : S) := disjoint_singleton_right.mpr fresh
    have tally : d G X x + d G Y x ≤ d G univ x := by
      have h := Greedy.mono (G:=G) (Subset.refl ({x} : S)) (subset_univ (X ∪ Y))
      have e : inc G {x} (X ∪ Y) = inc G {x} X + inc G {x} Y := by
        simp only [inc,sum_singleton,sum_union p]
      rw [e,← sum_d,← sum_d,← sum_d,sum_singleton,sum_singleton,sum_singleton] at h
      exact h
    have add (W : S) (h : Disjoint ({x} : S) W) :
        inc G ({x} ∪ W) ({x} ∪ W) = inc G W W + 2*d G W x := by
      rw [expand G h,← sum_d G {x} W,sum_singleton]
      simp [inc]
    have all : {x} ∪ (X ∪ Y) ∪ U = univ := by
      rw [union_comm ({x} : S),union_assoc,singleton_union]
      exact q
    rw [sum_insert fresh]
    by_cases b : d G X x ≤ d G univ x / 2
    · have h : ({x} : S) ∪ X ∪ Y = {x} ∪ (X ∪ Y) := union_assoc _ _ _
      obtain ⟨A,B,u,v,s,t,c⟩ := ih ({x} ∪ X) Y
        (disjoint_union_left.mpr ⟨dy,p⟩) (by rw [h,all])
        (by rw [h]; exact disjoint_union_right.mpr ⟨du,hu⟩)
      refine ⟨A,B,u,v,Subset.trans subset_union_right s,t,?_⟩
      rw [add X dx] at c
      omega
    · have h : X ∪ ({x} ∪ Y) = {x} ∪ (X ∪ Y) := union_left_comm _ _ _
      obtain ⟨A,B,u,v,s,t,c⟩ := ih X ({x} ∪ Y)
        (disjoint_union_right.mpr ⟨dx.symm,p⟩) (by rw [h,all])
        (by rw [h]; exact disjoint_union_right.mpr ⟨du,hu⟩)
      refine ⟨A,B,u,v,s,Subset.trans subset_union_right t,?_⟩
      rw [add Y dy] at c
      omega

theorem edge_read {A B : S} (p : Disjoint A B) (q : A ∪ B = univ)
    (cheap : inc G A A + inc G B B ≤ 50) {i : V} (sub : nb G univ i ⊆ A)
    {k : ℕ} (lim : k + 1 ≤ 25) (few : A.card ≤ d G univ i + k) : Has G (k+1) := by
  let R := insert i (A \ nb G univ i)
  let c : V → Bool := fun v => decide (v ∈ A)
  have budget : R.card ≤ k + 1 := by
    have h := card_insert_le i (A \ nb G univ i)
    rw [card_sdiff_of_subset sub] at h
    unfold d at few
    unfold R
    omega
  have loss : ordered G c ≤ 50 := by
    rw [losses G p.symm ((union_comm _ _).trans q) c
      (fun v hv => decide_eq_false (disjoint_left.mp p.symm hv))
      (fun v hv => decide_eq_true hv)]
    omega
  have reads (v : V) (h : v ∉ R) : c v = true ↔ G.Adj v i := by
    simp only [c,decide_eq_true_eq]
    constructor
    · intro a
      have t : v ∈ nb G univ i := by
        by_contra n
        exact h (mem_insert_of_mem (mem_sdiff.mpr ⟨a,n⟩))
      exact (mem_filter.mp t).2.symm
    · exact fun e => sub (mem_filter.mpr ⟨mem_univ _,e.symm⟩)
  have det : Determines G R c := by
    intro x hx y hy eq
    exact Bool.eq_iff_iff.mpr ((reads x hx).trans
      ((eq i (mem_insert_self _ _)).trans (reads y hy).symm))
  exact (show Has G R.card from ⟨R,rfl,c,loss,det⟩).mono budget lim

theorem edge_budget (tf : G.CliqueFree 3) {i j : V} (e : G.Adj i j)
    {k : ℕ} (lim : k + 1 ≤ 25) (width : 24 ≤ d G univ i + d G univ j + 2*k)
    (budget : (∑ x ∈ univ \ (nb G univ i ∪ nb G univ j), d G univ x / 2) ≤ 25) :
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
  obtain ⟨A,B,u,v,s,t,c⟩ := edge_fill G (univ \ (X ∪ Y)) X Y p
    (union_sdiff_of_subset (subset_univ _))
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h')
  have loss : inc G A A + inc G B B ≤ 50 := by
    unfold X Y at c
    rw [zero i,zero j] at c
    omega
  have sz : A.card + B.card = 25 := by
    rw [← card_union_of_disjoint u,v,card_univ,Fintype.card_fin]
  by_cases h : A.card ≤ d G univ i + k
  · exact edge_read u v loss s lim h
  · exact edge_read u.symm ((union_comm _ _).trans v) (by omega) t lim (by omega)

theorem edge_three (tf : G.CliqueFree 3) (cap : ∀ x : V, d G univ x ≤ 11)
    {i j : V} (e : G.Adj i j) (wide : 20 ≤ d G univ i + d G univ j) :
    Has G 3 := by
  have p : Disjoint (nb G univ i) (nb G univ j) := by
    apply disjoint_left.mpr
    intro x a b
    exact tf {i,j,x} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨e,(mem_filter.mp a).2,(mem_filter.mp b).2⟩)
  let U := univ \ (nb G univ i ∪ nb G univ j)
  have small : U.card ≤ 5 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint p,card_univ,Fintype.card_fin]
    unfold d at wide
    omega
  apply edge_budget tf e (k:=2) (by decide) (by omega)
  have bound : (∑ x ∈ U, d G univ x / 2) ≤ ∑ _x ∈ U, (5 : ℕ) :=
    sum_le_sum fun x _ => by have := cap x; omega
  rw [sum_const,smul_eq_mul] at bound
  exact le_trans bound (by omega)

theorem edge_has (tf : G.CliqueFree 3) (cap : ∀ x : V, d G univ x ≤ 11)
    {i j : V} (e : G.Adj i j) (wide : 20 ≤ d G univ i + d G univ j) :
    Has G 6 :=
  (edge_three tf cap e wide).mono (by decide) (by decide)

end SixRoots.Pivot
#print axioms SixRoots.Pivot.edge_fill
#print axioms SixRoots.Pivot.edge_read
#print axioms SixRoots.Pivot.edge_budget
#print axioms SixRoots.Pivot.edge_three
#print axioms SixRoots.Pivot.edge_has
