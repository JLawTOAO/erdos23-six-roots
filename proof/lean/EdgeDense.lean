-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeStar
/-!
At least four exceptional degree-six crossing rows occur on the size-13
side when no cap shift is available. The equality case would partition
sixteen into summands of size three.
-/
namespace SixRoots.Pivot
open Finset Greedy Project Side
open scoped Classical
variable {G : Graph} {X Y U : S}

theorem Case.unreadyMany3 (f : Case G X Y 3) (sx : X.card = 13) (sy : Y.card = 12)
    (nr : ¬∃ i ∈ X, Ready G X Y i) : 33 ≤ inc G X X := by
  let H := X.filter (fun x => d G Y x = 6)
  have sub : H ⊆ X := filter_subset _ _
  have six (i : V) (hi : i ∈ H) : d G Y i = 6 := (mem_filter.mp hi).2
  have bound (i : V) (hi : i ∈ X \ H) : d G Y i ≤ 5 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    have ne : d G Y i ≠ 6 := fun t => b (mem_filter.mpr ⟨a,t⟩)
    have c := f.ct3 sy a
    omega
  have c := sum_cap G bound
  have hi : inc G H Y = H.card * 6 := by
    rw [← sum_d,sum_congr rfl six,sum_const,smul_eq_mul]
  have e := f.high
  rw [pieces G Y sub,hi] at e
  have n := card_le_card sub
  rw [card_sdiff_of_subset sub] at c
  have many : 4 ≤ H.card := by omega
  let p (i : V) (h : i ∈ H) := f.highCap3 sy nr (sub h) (six i h)
  have ind : Free G H := by
    intro i a j b adj
    have t := f.caps.edge i j adj
    have u := (p i a).2.1
    have v := (p j b).2.1
    omega
  have low (i : V) (h : i ∈ H) : 4 ≤ d G X i := (p i h).1
  have a := sum_floor G low
  have b := insideFree G sub ind
  by_contra! small
  have four (i : V) (h : i ∈ H) : d G X i = 4 := by
    by_contra! different
    have t := low i h
    have w : (∑ _x ∈ H, 4) < ∑ x ∈ H, d G X x := sum_lt_sum low ⟨i,h,by omega⟩
    rw [sum_const,smul_eq_mul,sum_d] at w
    omega
  have five (i : V) (h : i ∈ X \ H) : d G Y i = 5 := by
    by_contra! different
    have t := bound i h
    have w : (∑ x ∈ X \ H, d G Y x) < ∑ _x ∈ X \ H, 5 :=
      sum_lt_sum bound ⟨i,h,by omega⟩
    rw [sum_d,sum_const,smul_eq_mul,card_sdiff_of_subset sub] at w
    omega
  have m := pieces G X sub
  have q := pieces G H sub
  rw [to_zero G H ind,sym G X H] at q
  have equal (i : V) (h : i ∈ X \ H) : d G H i = d G X i := by
    have le (x : V) (_ : x ∈ X \ H) : d G H x ≤ d G X x :=
      card_le_card (filter_subset_filter _ sub)
    by_contra! different
    have t := le i h
    have w : (∑ x ∈ X \ H, d G H x) < ∑ x ∈ X \ H, d G X x :=
      sum_lt_sum le ⟨i,h,by omega⟩
    rw [sum_d,sum_d] at w
    omega
  have mult : 3 ∣ inc G (X \ H) X := by
    rw [← sum_d]
    refine dvd_sum fun i h => ?_
    by_cases z : d G X i = 0
    · rw [z]
      exact dvd_zero _
    have pos := Nat.pos_of_ne_zero z
    rw [← equal i h] at pos
    obtain ⟨j,u⟩ := card_pos.mp pos
    obtain ⟨v,w⟩ := mem_filter.mp u
    have two := (p j v).2.2 (four j v) i (mem_filter.mpr ⟨(mem_sdiff.mp h).1,w.symm⟩)
    have d' := f.dg (mem_sdiff.mp h).1
    have t := five i h
    omega
  omega

theorem Case.noPureSeven3 (f : Case G X Y 3) (sx : X.card = 12) (sy : Y.card = 13)
    (many : 25 ≤ inc G Y Y) {i : V} (hi : i ∈ X) (pure : d G X i = 0) :
    d G Y i ≤ 6 := by
  by_contra! big
  have t := f.toSeven3 sy hi
  have r : Ready G X Y i := by
    refine ⟨by omega,fun x hx => ?_⟩
    have z : 0 < d G X i := card_pos.mpr ⟨x,hx⟩
    omega
  obtain ⟨L,s,n,u,w⟩ := f.boundary hi r
  have cap (x : V) (h : x ∈ L) : d G Y x ≤ 2 := by
    have a := f.turn.ct3 sx (s h)
    have b := f.rev.dg (s h)
    have c := w x h
    omega
  have p := outsideFree G s u
  have a := sum_cap G cap
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.unreadyMany3
#print axioms SixRoots.Pivot.Case.noPureSeven3
