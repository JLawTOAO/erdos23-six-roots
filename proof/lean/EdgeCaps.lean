-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeSixCap
/-!
If all six-crossing vertices on the 13-side are extraordinary, their
internal edges consume at least sixteen units of ordinary loss.
-/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y : S}

theorem Case.unreadyMany2 (f : Case G X Y 2) (bad : ¬ Has G 6)
    (sx : X.card = 13) (sy : Y.card = 12)
    (nr : ¬∃ i ∈ X, Ready G X Y i) : 31 ≤ inc G X X := by
  let H := X.filter fun x => d G Y x = 5+1
  have sub : H ⊆ X := filter_subset _ _
  have six (x : V) (h : x ∈ H) : d G Y x = 6 := (mem_filter.mp h).2
  have cap (x : V) (h : x ∈ X) : d G Y x ≤ 6 := f.ct2 sy h
  have tall (x : V) (h : x ∈ H) : 4 ≤ d G X x := by
    have r := f.dg (sub h)
    have c := six x h
    by_contra! low
    apply nr
    refine ⟨x,sub h,by omega,fun z hz => ?_⟩
    obtain ⟨u,v⟩ := mem_filter.mp hz
    have m := f.smallProduct (sub h) u v (by omega)
    omega
  have ind : Free G H := by
    intro i a j b e
    have t := f.cap19 e
    rw [six i a,six j b] at t
    have u := tall i a
    have v := tall j b
    omega
  by_contra! few
  have cost := insideFree G sub ind
  have floor := sum_floor G tall
  have h := f.high
  have count : H.card = 3 := by
    have z := sum_extra G (m:=5) (Subset.refl X) cap
    change inc G X Y ≤ X.card * 5 + H.card at z
    omega
  have five (x : V) (hx : x ∈ X \ H) : d G Y x = 5 := by
    have lim (z : V) (a : z ∈ X \ H) : d G Y z ≤ 5 := by
      obtain ⟨u,w⟩ := mem_sdiff.mp a
      have t := cap z u
      by_contra! big
      exact w (mem_filter.mpr ⟨u,by omega⟩)
    by_contra! ne
    have z := lim x hx
    have u : (∑ i ∈ X \ H, d G Y i) < ∑ _i ∈ X \ H, 5 :=
      sum_lt_sum lim ⟨x,hx,by omega⟩
    rw [sum_d,sum_const,smul_eq_mul,card_sdiff_of_subset sub] at u
    have a := sum_cap G (m:=6) (X:=H) (Y:=Y) (fun i t => (six i t).le)
    rw [pieces G Y sub] at h
    omega
  have link (i : V) (hi : i ∈ H) (j : V) (hj : j ∈ X) (e : G.Adj i j) :
      d G X i + d G X j ≤ 6 ∧ d G Y j = 5 := by
    have c := five j (mem_sdiff.mpr ⟨hj,fun l => ind i hi j l e⟩)
    have u := six i hi
    refine ⟨?_,c⟩
    by_contra! big
    apply bad
    refine f.richEnd (sub hi) hj e ?_ (by omega) (m:=5) (n:=2) cap u count.le ?_
    · rw [f.total i,f.total j]
      omega
    omega
  have up (x : V) (hx : x ∈ H) : 5 ≤ d G X x := by
    have v := tall x hx
    by_contra! small
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < d G X x by omega)
    obtain ⟨u,e⟩ := mem_filter.mp hj
    have b := link x hx j u e
    have q := f.dg u
    have r := f.dg (sub hx)
    have t := six x hx
    have z := f.smallProduct u (sub hx) e.symm (by omega)
    omega
  have lo (x : V) (hx : x ∈ X \ H) : d G H x ≤ 1 := by
    by_contra! big
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < d G H x by omega)
    obtain ⟨u,e⟩ := mem_filter.mp hj
    have b := link j u x (mem_sdiff.mp hx).1 e.symm
    have r := up j u
    have a : d G H x ≤ d G X x := card_le_card (filter_subset_filter _ sub)
    omega
  have q := sum_floor G up
  have t := sum_cap G lo
  rw [card_sdiff_of_subset sub] at t
  have eq := pieces G H sub
  rw [sym G X H,to_zero G H ind] at eq
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.unreadyMany2
