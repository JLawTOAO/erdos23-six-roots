-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Adapted from @JLawTOAO, Left to Solve #201354. See NOTICE.
import HighPaint
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Split11

/- six-reference. Reserving four individual labels in addition to the two pivots. -/

theorem fourTop (D : Bag) (w : V → ℕ) (h : 4 ≤ D.card) :
    ∃ F ⊆ D, F.card = 4 ∧ 4 * ∑ i ∈ D, w i ≤ D.card * ∑ i ∈ F, w i := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases eq : D.card = 4
    · exact ⟨D,Subset.rfl,eq,by rw [eq]⟩
    obtain ⟨b,hb,hm⟩ := exists_min_image D w (card_pos.mp (by omega))
    have he : (D.erase b).card + 1 = D.card := by
      rw [card_erase_of_mem hb]
      omega
    obtain ⟨F,hF,hc,hw⟩ := ih (D.erase b) (erase_ssubset hb) (by omega)
    refine ⟨F,Subset.trans hF (erase_subset _ _),hc,?_⟩
    have hsum : D.card * w b ≤ ∑ i ∈ D, w i := by
      simpa using (sum_le_sum (s:=D) (f:=fun _ => w b) hm)
    have hdel := sum_erase_add D w hb
    have bound : (D.erase b).card * (4 * ∑ i ∈ D, w i) ≤
        D.card * (4 * ∑ i ∈ D.erase b, w i) := by
      rw [← he] at hsum ⊢
      nlinarith only [hsum,hdel,congrArg (fun z => (D.erase b).card * z) hdel]
    have mid := bound.trans (Nat.mul_le_mul_left _ hw)
    rw [Nat.mul_left_comm D.card] at mid
    exact Nat.le_of_mul_le_mul_left mid (by omega)

def surcharge (d₀ a₀ : ℕ) : ℕ := if d₀=12 then if 2 ≤ a₀ then 0 else 2 else 3

theorem selection {D : Bag} {d₀ a₀ : ℕ} (w : V → ℕ)
    (size : d₀=12 ∨ d₀=13) (cap : D.card + a₀ + 6 ≤ d₀) :
    ∃ F ⊆ D, F.card ≤ 4 ∧
      6 * ∑ i ∈ D, w i ≤ 6 * ∑ i ∈ F, w i + surcharge d₀ a₀ * ∑ i ∈ D, w i := by
  by_cases smallD : D.card ≤ 4
  · exact ⟨D,Subset.rfl,smallD,by omega⟩
  obtain ⟨F,hf,hc,hw⟩ := fourTop D w (by omega)
  refine ⟨F,hf,hc.le,?_⟩
  rcases size with rfl|rfl
  · have hm := Nat.mul_le_mul_right (∑ i ∈ F, w i) (by omega : D.card ≤ 6)
    rw [surcharge, if_pos rfl, if_neg (by omega)]
    omega
  · have hm := Nat.mul_le_mul_right (∑ i ∈ F, w i) (by omega : D.card ≤ 7)
    simp only [surcharge,show (13:ℕ) ≠ 12 by decide,if_false]
    omega

def diff (J T : Bag) : ℕ := loss J T true - h J T

def flips (G : Graph) (x : V) (T : Bag) : Bag :=
  (S G x).filter (fun i => loss (row G (R G x) i) T false < loss (row G (R G x) i) T true)

def keep (F : Bag) (i : V) : Bool := decide (i ∉ F)

theorem flipsSum (G : Graph) (x : V) (T : Bag) :
    ∑ i ∈ flips G x T, diff (row G (R G x) i) T =
    ∑ i ∈ S G x, diff (row G (R G x) i) T := by
  apply sum_subset (filter_subset _ _)
  intro i hi hn
  have hu := mt (fun hbad => mem_filter.mpr ⟨hi,hbad⟩ : _ → i ∈ flips G x T) hn
  unfold diff h
  omega

theorem amountKeep (G : Graph) (x : V) (T F : Bag) (sub : F ⊆ flips G x T) :
    amount G x T (keep F) + ∑ i ∈ F, diff (row G (R G x) i) T =
    cost G x T + ∑ i ∈ flips G x T, diff (row G (R G x) i) T := by
  let A := S G x
  have incl : F ⊆ A := Subset.trans sub (filter_subset _ _)
  have eq : F = A.filter (fun i => i ∈ F) := by
    ext i
    exact ⟨fun hi => mem_filter.mpr ⟨incl hi,hi⟩,fun hi => (mem_filter.mp hi).2⟩
  rw [flipsSum,show (∑ i ∈ F, diff (row G (R G x) i) T) =
      ∑ i ∈ S G x, if i ∈ F then diff (row G (R G x) i) T else 0
      by rw [← sum_filter]; exact congrArg (fun D => ∑ i ∈ D, diff (row G (R G x) i) T) eq]
  unfold amount cost
  rw [add_assoc,add_assoc,← sum_add_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  by_cases hF : i ∈ F
  · have hx : loss (row G (R G x) i) T false < loss (row G (R G x) i) T true :=
      (mem_filter.mp (sub hF)).2
    simp [keep,hF,h,min_eq_right hx.le]
  · simp only [keep,hF,not_false_eq_true,decide_true,if_false,diff,h]
    omega

end Split11
end
#print axioms Split11.fourTop
#print axioms Split11.selection
#print axioms Split11.flipsSum
#print axioms Split11.amountKeep
