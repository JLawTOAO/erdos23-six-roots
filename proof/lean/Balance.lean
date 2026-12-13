-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Limits
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y U : S} {k : ℕ}

theorem to_zero (G : Graph) (X : S) (free : Free G X) : inc G X X = 0 := by
  apply sum_eq_zero
  intro i hi
  exact sum_eq_zero fun j hj => by simp [free i hi j hj]

theorem Frame.skip (f : Frame G X Y k) (v : ∀ i ∈ X, d G Y i ≤ 11)
    (a : 12 ≤ Y.card) {i : V} (h : i ∈ X) :
    ∃ j ∈ Y, ¬G.Adj i j := by
  by_contra! w
  have e : nb G Y i = Y := filter_eq_self.mpr w
  have c := v i h
  rw [d,e] at c
  omega

theorem Case.not11 (f : Case G X Y 4) (sz : Y.card = 11) : False := by
  have xs : X.card = 14 := by have := f.size; omega
  have all (i : V) (hi : i ∈ X) : d G Y i = 5 := by
    have b := f.five hi sz.le
    by_contra! ne
    have u : ∑ x ∈ X, d G Y x < ∑ _x ∈ X, 5 :=
      sum_lt_sum (fun _ h => f.five h sz.le) ⟨i,hi,by omega⟩
    rw [sum_d,sum_const,smul_eq_mul,xs] at u
    have := f.high
    omega
  have every (i : V) (hi : i ∈ X) (positive : 0 < gap G X Y i) : 4 ≤ gap G X Y i := by
    have r : Ready G X Y i := by
      refine ⟨by rw [all i hi,sz],?_⟩
      intro z u
      obtain ⟨a,b⟩ := mem_filter.mp u
      have t := f.smallProduct hi a b (by omega)
      rw [all i hi,sz] at t
      omega
    have l := f.room hi r (by omega)
    rw [← sum_d,sum_congr (s₁:=nb G X i) rfl (fun x hx => all x (mem_filter.mp hx).1),sum_const,smul_eq_mul] at l
    change d G X i * 5 ≤ 6 at l
    have m := f.dg hi
    rw [all i hi] at m
    omega
  have pos (i : V) (hi : i ∈ X) : 0 < gap G X Y i := by
    by_contra! low
    have deg := f.dg hi
    rw [all i hi] at deg
    obtain ⟨j,hj,e,_,b⟩ := f.pivot hi (by omega)
    have t := f.cap19 e
    have m := f.dg hj
    rw [all i hi,all j hj] at t
    rw [all j hj] at m
    have h := every j hj (by omega)
    have a := f.adjacent hi hj e
    rw [all i hi,sz] at b
    have v : gap G X Y j = 4 := by omega
    rw [v,show gap G X Y i = 0 by omega] at b
    omega
  have freeX : Free G X := by
    intro i hi j hj e
    have a := every i hi (pos i hi)
    have b := every j hj (pos j hj)
    have c := f.adjacent hi hj e
    omega
  have high (i : V) (hi : i ∈ Y) : 4 < gap G Y X i := by
    obtain ⟨j,hj,n⟩ := f.rev.skip (fun x _ => (Nat.le_add_left _ _).trans (f.turn.cap11 x))
      (by omega) hi
    have z : d G X j = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun a h =>
      freeX j hj a (mem_filter.mp h).1 (mem_filter.mp h).2)
    have m := f.dg hj
    rw [all j hj] at m
    exact f.missed hj (by omega) hi fun e => n e.symm
  have freeY : Free G Y := by
    intro i hi j hj e
    have a := high i hi
    have b := high j hj
    have c := f.rev.adjacent hi hj e
    omega
  have e := f.opt
  rw [to_zero G X freeX,to_zero G Y freeY] at e
  have h := f.cross
  have b : inc G X Y = 70 := by
    rw [← sum_d,sum_congr rfl all,sum_const,smul_eq_mul,xs]
  have t := f.many
  omega

theorem Case.balanced (f : Case G X Y 4) : 12 ≤ Y.card ∧ Y.card ≤ 13 := by
  have u := f.eleven
  have v := f.turn.eleven
  have a := f.size
  have b : Y.card ≠ 11 := f.not11
  have c : X.card ≠ 11 := f.turn.not11
  omega

theorem Case.strict (f : Case G X Y 4) (sz : X.card = 12) {i : V} (h : i ∈ X) :
    0 < gap G X Y i := by
  by_contra! low
  have a := f.swap (singleton_subset_iff.mpr h) (by simp [Free])
    (by simpa using (Nat.eq_zero_of_le_zero low))
  have b := a.turn.balanced
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr h),card_singleton,sz] at b
  exact (by decide : ¬ (12 ≤ 12 - 1)) b.1
end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.not11
#print axioms SixRoots.Pivot.Case.balanced
#print axioms SixRoots.Pivot.Case.strict
