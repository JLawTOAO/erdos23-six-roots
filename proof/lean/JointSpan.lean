-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Balance23
/-! Ordered summation over distinct pivots. Diagonal terms are restored
explicitly before double counting the common-neighbor term. -/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y P : S}

theorem commonRow (G : Graph) (P Y : S) (i : V) :
    (∑ j ∈ P, (nb G Y i ∩ nb G Y j).card) = ∑ y ∈ nb G Y i, d G P y := by
  rw [sum_d,sym,← sum_d]
  apply sum_congr rfl
  intro j _
  unfold d
  apply congrArg card
  ext y
  simp [nb,and_assoc,and_comm,and_left_comm]

theorem commonTotal (G : Graph) (P Y : S) :
    (∑ i ∈ P, ∑ j ∈ P, (nb G Y i ∩ nb G Y j).card) =
    ∑ y ∈ Y, d G P y * d G P y := by
  simp_rw [commonRow]
  have change (i : V) : (∑ y ∈ nb G Y i, d G P y) =
      ∑ y ∈ Y, if G.Adj i y then d G P y else 0 := sum_filter _ _
  simp_rw [change]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_filter]
  simp only [sum_const,smul_eq_mul]
  have e : P.filter (fun i => G.Adj i y) = nb G P y := by ext; simp [nb,G.adj_comm]
  rw [e]
  rfl

theorem jointSum (G : Graph) (Y P : S) (L : V → V → ℕ)
    (bound : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (nb G Y i ∪ nb G Y j).card ≤ 8 + L i j) :
    2*(P.card-1)*inc G P Y + inc G P Y ≤
      8*P.card*(P.card-1) + (∑ i ∈ P, ∑ j ∈ P.erase i, L i j) +
        ∑ y ∈ Y, d G P y * d G P y := by
  by_cases empty : P = ∅
  · subst P
    simp [inc]
  have row (i : V) (hi : i ∈ P) :
      (∑ j ∈ P, (d G Y i + d G Y j)) ≤
      d G Y i + ((P.card-1)*8 + ∑ j ∈ P.erase i, L i j) +
      (∑ j ∈ P, (nb G Y i ∩ nb G Y j).card) := by
    have h : (∑ j ∈ P, (nb G Y i ∪ nb G Y j).card) ≤
        d G Y i + ((P.card-1)*8 + ∑ j ∈ P.erase i, L i j) := by
      rw [← add_sum_erase _ _ hi,union_idempotent]
      have q := sum_le_sum (s:=P.erase i) (fun j hj =>
        bound i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
      rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hi] at q
      exact Nat.add_le_add_left q _
    have eq : (∑ j ∈ P, (d G Y i + d G Y j)) =
        (∑ j ∈ P, (nb G Y i ∪ nb G Y j).card) + ∑ j ∈ P, (nb G Y i ∩ nb G Y j).card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => (card_union_add_card_inter _ _).symm
    rw [eq]
    exact Nat.add_le_add_right h _
  have q := sum_le_sum row
  rw [sum_add_distrib,commonTotal,sum_add_distrib,sum_d,sum_add_distrib,sum_const,
    smul_eq_mul] at q
  have e : (∑ i ∈ P, ∑ j ∈ P, (d G Y i + d G Y j)) = 2*P.card*inc G P Y := by
    simp_rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,sum_d]
    ring
  rw [e] at q
  have r : P.card * ((P.card-1)*8) = 8*P.card*(P.card-1) := by ring
  have n := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  have t : 2*P.card*inc G P Y =
      2*(P.card-1)*inc G P Y + 2*inc G P Y := by
    conv => lhs; rw [show P.card = (P.card-1)+1 by omega]
    ring
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.commonRow
#print axioms SixRoots.Pivot.commonTotal
#print axioms SixRoots.Pivot.jointSum
