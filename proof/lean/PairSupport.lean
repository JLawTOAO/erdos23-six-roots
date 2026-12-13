-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import JointSpan
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y P : S}

theorem Case.support (f : Case G X Y 2) (sy : Y.card = 13) (s : P ⊆ X)
    (L : V → V → ℕ)
    (bound : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (nb G Y i ∪ nb G Y j).card ≤ 8 + L i j) :
    2*(P.card-1)*inc G P Y ≤ 8*P.card*(P.card-1) +
      (∑ i ∈ P, ∑ j ∈ P.erase i, L i j) + 5*inc G P Y := by
  have a := jointSum G Y P L bound
  have b : ∀ y ∈ Y, d G P y * d G P y ≤ 6 * d G P y := by
    intro y hy
    have sx : X.card = 12 := by have := f.size;omega
    have h := f.turn.ct2 sx hy
    exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset_filter (G.Adj y) s)).trans h)
  have c := sum_le_sum b
  rw [← mul_sum,sum_d,sym G Y P] at c
  omega

theorem Case.support2 (f : Case G X Y 2) (sy : Y.card = 13) (s : P ⊆ X)
    (L : V → V → ℕ)
    (bound : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (nb G Y i ∪ nb G Y j).card ≤ 8 + L i j)
    (few : ∀ y ∈ Y, d G (X \ P) y ≤ 3) :
    2*(P.card-1)*inc G P Y ≤ 8*P.card*(P.card-1) +
      (∑ i ∈ P, ∑ j ∈ P.erase i, L i j) + (8*inc G P Y - 174) := by
  have a := jointSum G Y P L bound
  have b : ∀ y ∈ Y, d G P y * d G P y + 6 * d G X y ≤ 9 * d G P y + 18 := by
    intro y hy
    have sx : X.card = 12 := by have := f.size;omega
    have h := f.turn.ct2 sx hy
    have v := few y hy
    have t := minus G y s
    have n : d G P y ≤ 6 := by omega
    interval_cases (d G P y) <;> omega
  have c := sum_le_sum b
  rw [sum_add_distrib,← mul_sum,sum_d,sym G Y X,
    sum_add_distrib,← mul_sum,sum_d,sym G Y P,sum_const,smul_eq_mul,sy] at c
  have m := f.high
  omega

theorem Case.support0 (f : Case G X Y 2) (sy : Y.card = 13) (s : P ⊆ X)
    (bound : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (nb G Y i ∪ nb G Y j).card ≤ 8) :
    2*(P.card-1)*inc G P Y ≤ 8*P.card*(P.card-1) + 5*inc G P Y := by
  simpa using f.support sy s (fun _ _ => 0) bound

theorem Case.support20 (f : Case G X Y 2) (sy : Y.card = 13) (s : P ⊆ X)
    (bound : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (nb G Y i ∪ nb G Y j).card ≤ 8)
    (few : ∀ y ∈ Y, d G (X \ P) y ≤ 3) :
    2*(P.card-1)*inc G P Y ≤ 8*P.card*(P.card-1) + (8*inc G P Y - 174) := by
  simpa using f.support2 sy s (fun _ _ => 0) bound few

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.support
#print axioms SixRoots.Pivot.Case.support2
#print axioms SixRoots.Pivot.Case.support0
#print axioms SixRoots.Pivot.Case.support20
