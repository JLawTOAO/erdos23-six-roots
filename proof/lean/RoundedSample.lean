-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UGrams
/-!
Integer sampling for the six-reference theorem.
Uses the seven-root exterior counting lemmas from wcwishson's #269742
in a common counting namespace. The integer
constraint below works for arbitrary signed exterior statistics.
-/
namespace U9.Eval
open Local Finset
open scoped Classical

def nondiag (f : V → ℤ) (x y : V) : ℤ := if x = y then 0 else f x * f y

theorem nondiag_sum (T : Finset V) (f : V → ℤ) :
    (∑ x ∈ T, ∑ y ∈ T, nondiag f x y) + (∑ x ∈ T, f x * f x) =
    (∑ x ∈ T, f x) * ∑ x ∈ T, f x := by
  rw [← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  have diag : (∑ y ∈ T, if y = x then f x * f x else 0) = f x * f x := by simp [hx]
  rw [← diag, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x = y
  · subst y
    simp [nondiag]
  simp [nondiag,h,Ne.symm h]

def correction (k a : ℤ) := a*a - (2*k+1)*a

def rounded (R S : Finset V) (k : ℤ) (f : V → ℤ) :=
  153 * (∑ x ∈ S \ R, ∑ y ∈ S \ R, nondiag f x y) +
    9 * (∑ x ∈ S \ R, correction k (f x)) + k*(k+1)

theorem rounded_sum (R : Finset V) (hr : R.card = 7) (k : ℤ) (f : V → ℤ) :
    (∑ S ∈ pairSamples R, rounded R S k f) =
      153 * ((∑ x ∈ univ \ R, f x)-k)*((∑ x ∈ univ \ R, f x)-k-1) := by
  have sc : (pairSamples R).card = 153 := by
    rw [pairSamples, card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega),
      card_univ, Fintype.card_fin, hr]
    decide
  have h := nondiag_sum (univ \ R) f
  unfold rounded
  rw [sum_add_distrib,sum_add_distrib,sum_const,sc,nsmul_eq_mul,← mul_sum,← mul_sum,
    countOne R hr,countTwo R hr _ (by simp [nondiag])]
  unfold correction
  rw [sum_sub_distrib,← mul_sum,eq_sub_of_add_eq h]
  norm_num
  ring

theorem rounded_nonneg (R : Finset V) (hr : R.card = 7) (k : ℤ) (f : V → ℤ) :
    0 ≤ ∑ S ∈ pairSamples R, rounded R S k f := by
  rw [rounded_sum _ hr,mul_assoc]
  refine mul_nonneg (by decide) ?_
  by_cases e : (∑ x ∈ univ \ R, f x) ≤ k
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact mul_nonneg (by omega) (by omega)

theorem rounded_pair {R S : Finset V} {x y : V} (h : S \ R = {x,y}) (ne : x ≠ y)
    (k : ℤ) (f : V → ℤ) :
    rounded R S k f = 306*f x*f y + 9*(correction k (f x)+correction k (f y)) + k*(k+1) := by
  simp [rounded,h,nondiag,ne,Ne.symm ne]
  ring

theorem rounded_bits {R S : Finset V} {x y : V} (h : S \ R = {x,y}) (ne : x ≠ y)
    (k : ℤ) (f : V → ℤ) (b : ∀ i, f i = 0 ∨ f i = 1) :
    rounded R S k f = 306*f x*f y - 18*k*(f x+f y) + k*(k+1) := by
  rw [rounded_pair h ne]
  unfold correction
  rcases b x with a|a <;> rcases b y with z|z <;> rw [a,z] <;> ring

end U9.Eval
#print axioms U9.Eval.nondiag_sum
#print axioms U9.Eval.rounded_sum
#print axioms U9.Eval.rounded_nonneg
#print axioms U9.Eval.rounded_pair
#print axioms U9.Eval.rounded_bits
