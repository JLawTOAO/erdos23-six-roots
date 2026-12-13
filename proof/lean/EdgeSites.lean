-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeCaps
import ThinEdges
import Forest
import PairSupport
/-!
The light smaller side. The vertices with gap at most two cover all its
edges. Three centers would leave a large family of noncenters with too
few possible internal neighbors.
-/
namespace SixRoots.Pivot
open Finset Greedy Project Side
open scoped Classical
variable {G : Graph} {X Y C P : S}

structure LightCut (G : Graph) (X Y C : S) : Prop extends Case G X Y 2 where
  sx : X.card = 12
  sy : Y.card = 13
  cheap : inc G X X ≤ 14
  six : ∀ x ∈ X, d G Y x ≤ 6
  pos : ∀ x ∈ X, 0 < gap G X Y x
  center : ∀ x, x ∈ C ↔ x ∈ X ∧ gap G X Y x ≤ 2
  outer : Free G (X \ C)

theorem LightCut.sub (f : LightCut G X Y C) : C ⊆ X := fun x h => ((f.center x).mp h).1

theorem LightCut.touch (f : LightCut G X Y C) {x : V} (h : x ∈ X \ C) :
    nb G X x ⊆ C := by
  intro z hz
  obtain ⟨u,v⟩ := mem_filter.mp hz
  exact of_not_not fun no => f.outer x h z (mem_sdiff.mpr ⟨u,no⟩) v

theorem LightCut.surplus (f : LightCut G X Y C) (s : P ⊆ X) :
    P.card * 6 ≤ inc G P Y + 4 := by
  have a := sum_cap G (X:=X \ P) (fun x h => f.six x (mem_sdiff.mp h).1)
  have b := f.high
  rw [pieces G Y s] at b
  rw [card_sdiff_of_subset s,f.sx] at a
  have c := card_le_card s
  rw [f.sx] at c
  omega

theorem LightCut.control (f : LightCut G X Y C) :
    inc G C Y + (C.filter fun x => gap G X Y x = 1).card ≤ inc G C X + C.card*2 := by
  have t (x : V) (h : x ∈ C) :
      d G Y x + (if gap G X Y x = 1 then 1 else 0) ≤ d G X x + 2 := by
    have a := f.dg (f.sub h)
    have b := ((f.center x).mp h).2
    split <;> omega
  have a := sum_le_sum t
  rw [sum_add_distrib,sum_d,sum_boole,Nat.cast_id,sum_add_distrib,sum_d,sum_const,smul_eq_mul] at a
  exact a

theorem LightCut.three (f : LightCut G X Y C) : C.card ≤ 3 := by
  have low := f.surplus f.sub
  have high := f.control
  have m := f.mantel C
  have q := split_inc G f.sub
  have b := f.cheap
  have h : inc G C X ≤ inc G X X := Greedy.mono f.sub (Subset.refl _)
  have a : C.card ≤ 4 := by omega
  by_contra! big
  rw [show C.card = 4 by omega] at m
  omega

theorem LightCut.low (f : LightCut G X Y C) {x : V} (h : x ∈ X \ C) :
    d G X x ≤ 2 := by
  by_contra! large
  have s := f.touch h
  have eq : nb G X x = C := eq_of_subset_of_card_le s (f.three.trans large)
  have q := f.ind x
  rw [eq] at q
  have a := insideFree G f.sub q
  have lo := f.surplus f.sub
  have hi := f.control
  have b := f.cheap
  unfold d at large
  rw [eq] at large
  omega

theorem LightCut.pays (f : LightCut G X Y C) {i x : V} (hi : i ∈ C)
    (two : gap G X Y i = 2) (hx : x ∈ X \ C) (e : G.Adj i x) : d G Y x ≤ 5 := by
  have a := f.low hx
  have b := f.dg (mem_sdiff.mp hx).1
  have sy := f.sy
  by_contra! large
  have m := f.smallProduct (mem_sdiff.mp hx).1 (f.sub hi) e.symm (by omega)
  omega

theorem LightCut.two (f : LightCut G X Y C) : C.card ≤ 2 := by
  by_contra! big
  have n : C.card = 3 := le_antisymm f.three big
  let W := C.filter fun x => gap G X Y x = 1
  let P := X \ C
  have s : P ⊆ X := sdiff_subset
  have np : P.card = 9 := by rw [show P = X \ C from rfl,card_sdiff_of_subset f.sub,n,f.sx]
  have a := f.surplus f.sub
  have c := f.control
  change inc G C Y + W.card ≤ inc G C X + C.card*2 at c
  have m := f.mantel C
  rw [n] at m
  have q := split_inc G f.sub
  have b := f.cheap
  have h := f.high
  rw [pieces G Y f.sub] at h
  change 66 + 2 ≤ inc G C Y + inc G P Y at h
  have cost := pieces G X f.sub
  change inc G X X = inc G C X + inc G P X at cost
  have all := sum_cap G (X:=P) (fun x hx => f.six x (s hx))
  have witness : ∃ x ∈ P, d G X x > 0 ∧ d G Y x = 6 := by
    by_contra! no
    have v (x : V) (hx : x ∈ P) : d G X x + 2*d G Y x ≤ 12 := by
      have v1 := f.low hx
      have v2 := f.six x (s hx)
      by_cases g : d G X x > 0
      · have := no x hx g
        omega
      omega
    have l := sum_le_sum v
    rw [sum_add_distrib,sum_d,← mul_sum,sum_d,sum_const,smul_eq_mul] at l
    omega
  have sees (x : V) (hx : x ∈ P) (six : d G Y x = 6) : nb G X x ⊆ W := by
    intro j v
    have hj := f.touch hx v
    have hj' := f.sub hj
    have p := f.pos j hj'
    have l := ((f.center j).mp hj).2
    apply mem_filter.mpr
    refine ⟨hj,?_⟩
    by_contra! ne
    have t := f.pays hj (by omega) hx (mem_filter.mp v).2.symm
    omega
  obtain ⟨i,hi,r,t⟩ := witness
  have vw : 0 < W.card := lt_of_lt_of_le r (card_le_card (sees i hi t))
  have nw : W.card = 1 := by omega
  have every (x : V) (hx : x ∈ P) : d G Y x = 6 := by
    by_contra! ne
    have up (z : V) (hz : z ∈ P) : d G Y z ≤ 6 := f.six z (s hz)
    have u := up x hx
    have v : (∑ z ∈ P, d G Y z) < ∑ _z ∈ P, 6 := sum_lt_sum up ⟨x,hx,by omega⟩
    rw [sum_d,sum_const,smul_eq_mul] at v
    omega
  have free : Free G W := fun x hx y hy e => e.ne (card_le_one.mp nw.le x hx y hy)
  have cheap : (∑ x ∈ W, gap G X Y x) ≤ 2 := by
    rw [sum_congr rfl (show ∀ x ∈ W, gap G X Y x = 1 from fun x hx => (mem_filter.mp hx).2),
      sum_const,smul_eq_mul,nw]
    decide
  have v := f.pool f.sy free cheap s (fun x hx => sees x hx (every x hx))
    (fun _ hy => f.turn.ct2 f.sx hy) ⟨i,hi,t⟩
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.LightCut.sub
#print axioms SixRoots.Pivot.LightCut.touch
#print axioms SixRoots.Pivot.LightCut.surplus
#print axioms SixRoots.Pivot.LightCut.control
#print axioms SixRoots.Pivot.LightCut.three
#print axioms SixRoots.Pivot.LightCut.low
#print axioms SixRoots.Pivot.LightCut.pays
#print axioms SixRoots.Pivot.LightCut.two
