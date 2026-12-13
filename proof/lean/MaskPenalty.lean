-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import RoundedSample
import TwentyThree
/-!
Charge an omitted coordinate only on
pairs of vertices that really need it. Nonnegativity uses a lower
bound on ordinary loss instead of all seven-reference rules failing.
Counting and ordered loss conventions from the six-reference adaptation of
wcwishson's #269742. The lemma permits any Boolean coloring.
-/
namespace SixRoots.Mask
open Finset U9.Eval
open scoped Classical
variable (G : SimpleGraph V) (T : S) (c : V → Bool)

def hit (i j : V) := i ∉ T ∧ j ∉ T ∧ c i ≠ c j ∧
  ∀ t ∈ T, G.Adj i t ↔ G.Adj j t

noncomputable def charge (i j : V) : ℤ := if hit G T c i j then 1 else 0

theorem reflect {i j : V} (h : hit G T c i j) : hit G T c j i :=
  ⟨h.2.1,h.1,Ne.symm h.2.2.1,fun t ht => (h.2.2.2 t ht).symm⟩

theorem hit_twice (h : ¬ Determines G T c) :
    (2:ℤ) ≤ ∑ i, ∑ j, charge G T c i j := by
  unfold Determines at h
  push Not at h
  obtain ⟨i,a,j,b,p,r⟩ := h
  have e : hit G T c i j := ⟨a,b,r,p⟩
  have ne : i ≠ j := fun w => r (congrArg c w)
  have pos (v w : V) : 0 ≤ charge G T c v w := by unfold charge; split <;> omega
  have one (v w : V) (q : hit G T c v w) :
      1 ≤ ∑ t, charge G T c v t := by
    have u := single_le_sum (fun x (_ : x ∈ (univ : S)) => pos v x) (mem_univ w)
    simpa only [charge,if_pos q] using u
  have z := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : S))
    (f:=fun v => ∑ w, charge G T c v w) (fun v _ _ => sum_nonneg fun w _ => pos v w)
  rw [sum_pair ne] at z
  have u := one i j e
  have v := one j i (reflect G T c e)
  omega

noncomputable def penalized (a : ℕ) (i j : V) : ℤ :=
  (if G.Adj i j ∧ c i = c j then 1 else 0) + a * charge G T c i j

theorem penalized_symm (a : ℕ) (i j : V) :
    penalized G T c a i j = penalized G T c a j i := by
  have h : hit G T c i j ↔ hit G T c j i := ⟨reflect G T c,reflect G T c⟩
  simp only [penalized,charge,h,G.adj_comm i j,eq_comm (a:=c i)]

theorem penalized_zero (a : ℕ) (i : V) : penalized G T c a i i = 0 := by
  simp [penalized,charge,hit]

theorem actual (a : ℕ) (b : 26 ≤ Seven.beta G + a)
    (bad : ¬Has G 6) (t : T.card = 6) :
    (52:ℤ) ≤ ∑ i, ∑ j, penalized G T c a i j := by
  have p : (0:ℤ) ≤ ∑ i, ∑ j, charge G T c i j := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    unfold charge
    split <;> omega
  have e : (∑ i, ∑ j, penalized G T c a i j) =
      (ordered G c : ℤ) + (a:ℤ) * (∑ i, ∑ j, charge G T c i j) := by
    simp only [penalized,ordered,sum_add_distrib,← mul_sum,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_zero,Nat.cast_one]
  rw [e]
  have k := Pivot.exact_loss G c
  by_cases m : Determines G T c
  · have z : 50 < ordered G c := lt_of_not_ge fun w => bad ⟨T,t,c,w,m⟩
    have q := mul_nonneg (Int.natCast_nonneg a) p
    omega
  have q := mul_le_mul_of_nonneg_left (hit_twice G T c m) (Int.natCast_nonneg a)
  have v := Seven.beta_le G c
  omega

theorem on_samples (a : ℕ) (b : 26 ≤ Seven.beta G + a)
    (bad : ¬Has G 6) (t : T.card = 6) {R : S} (s : R.card = 7) :
    0 ≤ ∑ U ∈ pairSamples R, pairScore R U (penalized G T c a) 26 := by
  rw [countScore _ s _ _ (penalized_symm G T c a) (penalized_zero G T c a)]
  exact mul_nonneg (by decide) (sub_nonneg.mpr (actual G T c a b bad t))

theorem universal_penalty (tf : G.CliqueFree 3) (bad : ¬Has G 6)
    (t : T.card = 6) {R : S} (s : R.card = 7) :
    0 ≤ ∑ U ∈ pairSamples R, pairScore R U (penalized G T c 2) 26 := by
  have k : 23 < Seven.beta G := lt_of_not_ge fun h => bad (Pivot.through23 G tf h)
  exact on_samples G T c 2 (by omega) bad t s

end SixRoots.Mask
#print axioms SixRoots.Mask.reflect
#print axioms SixRoots.Mask.hit_twice
#print axioms SixRoots.Mask.penalized_symm
#print axioms SixRoots.Mask.penalized_zero
#print axioms SixRoots.Mask.actual
#print axioms SixRoots.Mask.on_samples
#print axioms SixRoots.Mask.universal_penalty
