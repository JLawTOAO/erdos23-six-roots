-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import LowRows
import EdgeSixCap
import Bridge
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y : S} {i : V}

theorem Base.inner (b : Base G X Y i) :
    inc G (low G X Y) (miss G Y i) + (core G X Y).card + (marked G X Y i).card ≤
      inc G (low G X Y) X + (low G X Y).card := by
  let Z := low G X Y
  let T := core G X Y
  let Q := marked G X Y i
  have st : T ⊆ Z := filter_subset _ _
  have sq : Q ⊆ Z := (show Q ⊆ T from filter_subset _ _).trans st
  have e (W : S) (s : W ⊆ Z) : Z.filter (fun j => j ∈ W) = W := by
    ext j
    exact mem_filter.trans ⟨And.right,fun h => ⟨s h,h⟩⟩
  have p (j : V) (hj : j ∈ Z) : d G (miss G Y i) j + (if j ∈ T then 1 else (0:ℕ))
      + (if j ∈ Q then 1 else 0) ≤ d G X j + 1 := by
    by_cases q : j ∈ Q
    · have a : d G (miss G Y i) j < d G X j := (mem_filter.mp q).2
      split_ifs <;> omega
    rw [if_neg q,add_zero]
    by_cases t : j ∈ T
    · rw [if_pos t]
      exact Nat.add_le_add_right (b.coreCap t) _
    rw [if_neg t,add_zero]
    simpa using b.double (mem_filter.mp hj).1 (empty_subset _) (empty_subset _)
      (by simp [Free]) (by simp)
  have u := sum_le_sum p
  simp only [sum_add_distrib,sum_d,sum_boole,Nat.cast_id,e T st,e Q sq,sum_const,
    smul_eq_mul,mul_one] at u
  exact u

theorem Base.outer (b : Base G X Y i) :
    inc G (X \ low G X Y) (miss G Y i) + 1 ≤ (X \ low G X Y).card := by
  let W := X \ low G X Y
  have h : i ∈ W := mem_sdiff.mpr ⟨b.inside,fun z => by
    have := (mem_filter.mp z).2;have := b.rise;omega⟩
  have a : d G (miss G Y i) i = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun j hj => by
      obtain ⟨u,v⟩ := mem_filter.mp hj
      obtain ⟨y,n⟩ := mem_sdiff.mp u
      exact n (mem_filter.mpr ⟨y,v⟩)
  have u := sum_cap G (X:=W.erase i) (Y:=miss G Y i) (m:=1)
    fun _ v => b.outCap (mem_erase.mp v).2
  rw [card_erase_of_mem h,← sum_d] at u
  change inc G W _ + 1 ≤ W.card
  rw [← sum_d,← add_sum_erase _ _ h,a]
  have v := card_pos.mpr ⟨i,h⟩
  omega

theorem Base.squeeze (b : Base G X Y i) (few : inc G X X ≤ 30) :
    2*inc G X (miss G Y i) ≤ 32 + inc G X X := by
  have s : low G X Y ⊆ X := filter_subset _ _
  have a := b.inner
  have v := b.outer
  rw [card_sdiff_of_subset s,b.order] at v
  have u := card_le_card s
  rw [b.order] at u
  have n := b.thinCore few
  have t := split_inc G s
  rw [pieces G (miss G Y i) s]
  omega

theorem Base.impossible (b : Base G X Y i) (few : inc G X X ≤ 30) : False := by
  let M := miss G Y i
  have s : M ⊆ Y := sdiff_subset
  have y : nb G Y i ⊆ Y := filter_subset _ _
  have a := outsideFree G s (by
    unfold M miss
    rw [Finset.sdiff_sdiff_eq_self y]
    exact b.rev.ind i)
  have v (j : V) (h : j ∈ M) : d G Y j + 3 ≤ d G X j := by
    obtain ⟨p,n⟩ := mem_sdiff.mp h
    have r := b.cover b.inside b.ready p (fun z => n (mem_filter.mpr ⟨p,z⟩))
    have t := b.rev.dg p
    omega
  have z := sum_le_sum v
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_d,sum_d,sym G M X] at z
  have p : M.card = 6 := b.six
  have e : 2 * inc G X M ≤ 32 + inc G X X := b.squeeze few
  have k := b.opt
  have t := b.beta
  have r := Pair.sizeE G Y
  have m := sum_cap G (X:=nb G Y i) (Y:=X) (m:=6)
    (fun _ h => b.turn.lightSix2 b.bad6 t b.sz b.order (by omega) (y h))
  have u : (nb G Y i).card = 6 := by
    have sz := b.sz
    have := b.ready.1
    unfold d at this
    omega
  have n := b.high
  rw [sym G X Y,pieces G X y,sym G (Y \ nb G Y i) X] at n
  change _ ≤ inc G (nb G Y i) X + inc G X M at n
  omega
end SixRoots.Pivot
#print axioms SixRoots.Pivot.Base.inner
#print axioms SixRoots.Pivot.Base.outer
#print axioms SixRoots.Pivot.Base.squeeze
#print axioms SixRoots.Pivot.Base.impossible
