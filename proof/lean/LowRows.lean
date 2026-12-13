-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import ThinEdges
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y : S} {i j : V}

/-- The nonisolated part of the low-surplus graph. -/
noncomputable def core (G : Graph) (X Y : S) :=
  (low G X Y).filter fun j => 0 < d G (low G X Y) j

noncomputable def marked (G : Graph) (X Y : S) (i : V) :=
  (core G X Y).filter fun j => d G (miss G Y i) j < d G X j

theorem Base.outCap (b : Base G X Y i) (h : j ∈ X \ low G X Y) :
    d G (miss G Y i) j ≤ 1 := by
  obtain ⟨a,v⟩ := mem_sdiff.mp h
  have m : 3 ≤ gap G X Y j := Nat.lt_of_not_ge fun z => v (mem_filter.mpr ⟨a,z⟩)
  have u (l : V) (hl : l ∈ nb G X j) : d G X j + gap G X Y l ≤ 3 := by
    obtain ⟨p,q⟩ := mem_filter.mp hl
    have sz := b.sz
    have t := b.smallProduct a p q (by omega)
    have k := b.dg a
    omega
  have w : nb G X j ⊆ low G X Y := by
    intro l hl
    have z := u l hl
    have t : 0 < d G X j := card_pos.mpr ⟨l,hl⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hl).1,by omega⟩
  have cheap : (∑ z ∈ nb G X j, gap G X Y z) ≤ 2 := by
    have r := sum_le_sum (s:=nb G X j) (fun x hx =>
      show gap G X Y x ≤ 3 - d G X j from by have := u x hx;omega)
    rw [sum_const,smul_eq_mul] at r
    have q := b.ct2 b.sz a
    have e := b.dg a
    have bound : (nb G X j).card ≤ 3 := by change d G X j ≤ 3;omega
    unfold d at r
    interval_cases ((nb G X j).card) <;> omega
  have t := b.double a (Subset.refl _) w (b.ind j) cheap
  unfold d at t ⊢
  omega

theorem Base.coreCap (b : Base G X Y i) (h : j ∈ core G X Y) :
    d G (miss G Y i) j ≤ d G X j := by
  obtain ⟨p,q⟩ := mem_filter.mp h
  obtain ⟨z,m⟩ := card_pos.mp q
  obtain ⟨a,c⟩ := mem_filter.mp m
  have sub : ({z} : S) ⊆ nb G X j :=
    singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp a).1,c⟩)
  have u := b.double (mem_filter.mp p).1 sub (singleton_subset_iff.mpr a)
    (by simp [Free]) (by rw [sum_singleton];exact (mem_filter.mp a).2)
  rw [card_singleton] at u
  omega

theorem Base.matching (b : Base G X Y i) (h : j ∈ core G X Y \ marked G X Y i) :
    d G (core G X Y \ marked G X Y i) j ≤ 1 := by
  let W := core G X Y \ marked G X Y i
  have ok (k : V) (w : k ∈ W) : k ∈ X ∧ k ∈ low G X Y ∧
      d G X k ≤ d G (miss G Y i) k := by
    obtain ⟨a,c⟩ := mem_sdiff.mp w
    have l : k ∈ low G X Y := (mem_filter.mp a).1
    exact ⟨(mem_filter.mp l).1,l,le_of_not_gt (fun t => c (mem_filter.mpr ⟨a,t⟩))⟩
  by_contra! wide
  obtain ⟨k,hk,l,hl,ne⟩ := one_lt_card.mp wide
  obtain ⟨w,e⟩ := mem_filter.mp hk
  obtain ⟨y,m⟩ := mem_filter.mp hl
  obtain ⟨p,_,v⟩ := ok _ h
  obtain ⟨q,_,z⟩ := ok _ w
  have a := b.triple p q e (ok _ y).2.1 m ne.symm
  omega

theorem Base.thinCore (b : Base G X Y i) (few : inc G X X ≤ 30) :
    inc G (low G X Y) (low G X Y) ≤
      2*(core G X Y).card + 2*(marked G X Y i).card + 8 := by
  let Z := low G X Y
  let T := core G X Y
  have tz : T ⊆ Z := filter_subset _ _
  have tx : T ⊆ X := tz.trans (filter_subset _ _)
  have zero : inc G (Z \ T) Z = 0 := by
    rw [← sum_d]
    refine sum_eq_zero fun j h => ?_
    obtain ⟨a,c⟩ := mem_sdiff.mp h
    exact Nat.eq_zero_of_not_pos fun u => c (mem_filter.mpr ⟨a,u⟩)
  have zero' : inc G (Z \ T) T = 0 :=
    Nat.eq_zero_of_le_zero ((Greedy.mono (G:=G) (Subset.refl _) tz).trans zero.le)
  have e : inc G Z Z = inc G T T := by
    rw [pieces G Z tz,zero,add_zero,sym G T Z,pieces G T tz,zero',add_zero]
  rw [show inc G (low G X Y) (low G X Y) = inc G T T from e]
  apply b.thin (show marked G X Y i ⊆ T from filter_subset _ _)
    ((Greedy.mono tx tx).trans few) _ (fun _ h => b.matching h)
  intro j hj
  have a := tx (mem_filter.mp hj).1
  have u := b.stable a
  have v := b.cap11 j
  have w : d G T j ≤ d G X j := card_le_card (filter_subset_filter _ tx)
  omega
end SixRoots.Pivot
#print axioms SixRoots.Pivot.Base.outCap
#print axioms SixRoots.Pivot.Base.coreCap
#print axioms SixRoots.Pivot.Base.matching
#print axioms SixRoots.Pivot.Base.thinCore
