-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Adapted from @JLawTOAO, Left to Solve #201354. See NOTICE.
import HighPalette
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Split11

/- Local caps for the scaled cost and the exact low-edge branch. -/
def adjustedMerit (G : Graph) (x : V) (J : Bag) :=
  ∑ b ∈ R G x, adjusted G x J b

def capRow (n k : ℕ) :=
  if n=12 ∧ (k=4 ∨ k=6) then 3*k+2 else 3*k+3

theorem adjustedForm {G : Graph} {x : V} {J : Bag} (sub : J ⊆ R G x) (b : V) :
    adjusted G x J b =
      let t := d G J b
      let c := min t (1+J.card-t)
      6*c + surcharge (S G x).card (d G (S G x) b) * (t-c) := by
  unfold adjusted diff
  rw [lossTrue,scoreHit _ _ _ sub,hit _ _ _ sub]
  rfl

theorem adjustedZero {G : Graph} {x : V} {J : Bag} (sub : J ⊆ R G x) (hi : ind G J)
    (b : V) (hb : b ∈ J) : adjusted G x J b = 0 := by
  rw [adjustedForm sub,selfZero G J hi b hb]
  simp

theorem capScalar (n k t a₀ : ℕ) (ht : t ≤ k) :
    6*min t (1+k-t) + surcharge n a₀ * (t-min t (1+k-t)) ≤ capRow n k := by
  unfold surcharge capRow
  split_ifs <;> omega

theorem adjustedCap {G : Graph} {x : V} {J : Bag} (sub : J ⊆ R G x) (hi : ind G J) :
    adjustedMerit G x J ≤ ((R G x).card-J.card)*capRow (S G x).card J.card := by
  have hz := sum_eq_zero (adjustedZero sub hi)
  unfold adjustedMerit
  rw [← sum_sdiff sub,hz,add_zero,← card_sdiff_of_subset sub]
  calc
    _ ≤ ∑ _b ∈ R G x \ J, capRow (S G x).card J.card := by
      apply sum_le_sum
      intro b _
      rw [adjustedForm sub]
      exact capScalar _ _ _ _ (card_le_card (rowSub G J b))
    _ = _ := by simp

theorem capTwelve (k : ℕ) (hk : k ≤ 12) :
    (12-k)*capRow 12 k ≤ 126 ∧
    (k ≤ 4 → (12-k)*capRow 12 k < 114) ∧
    (k ≠ 5 → (12-k)*capRow 12 k ≤ 120) := by
  have num : ∀ k : Fin 13, (12-k.val)*capRow 12 k.val ≤ 126 ∧
      (k.val ≤ 4 → (12-k.val)*capRow 12 k.val < 114) ∧
      (k.val ≠ 5 → (12-k.val)*capRow 12 k.val ≤ 120) := by decide +kernel
  exact num ⟨k,by omega⟩

theorem capThirteen (k : ℕ) (hk : k ≤ 11) :
    (11-k)*capRow 13 k ≤ 108 := by
  have num : ∀ k : Fin 12, (11-k.val)*capRow 13 k.val ≤ 108 := by decide +kernel
  exact num ⟨k,by omega⟩

theorem exactLow {G : Graph} {x : V} {J : Bag} (sub : J ⊆ R G x)
    (hd : (S G x).card = 12) (he : edges G (R G x) ≤ 28)
    (hj : 5 ≤ J.card)
    (single : ∀ b ∈ R G x, 26 + d G (R G x) b ≤ edges G (R G x) + d G (S G x) b) :
    adjustedMerit G x J = 6 * merit G (R G x) J := by
  unfold adjustedMerit merit
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [adjustedForm sub,scoreHit _ _ _ sub]
  have h := single b hb
  have ht : d G J b ≤ d G (R G x) b := by
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨sub (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  simp only [surcharge,hd,if_true]
  split_ifs <;> omega

/- Five-row large-edge case. Charge one unit for each exterior edge
   via Split11.crossing, bounding the two parts separately. -/
theorem chargeFive {G : Graph} {x : V} {J : Bag} (ht : G.CliqueFree 3)
    (sub : J ⊆ R G x) (hi : ind G J)
    (hd : (S G x).card=12) (hn : (R G x).card=12) (hj : J.card=5) :
    2 * adjustedMerit G x J + edges G (R G x) ≤ 273 := by
  let B := R G x
  let L := small G B J
  let Y := big G B J
  let q := adjusted G x J
  have s : 2*(∑ b ∈ L, q b) + vol G B L ≤ L.card * 39 := by
    unfold vol
    rw [mul_sum,← sum_add_distrib]
    calc
      _ ≤ ∑ _b ∈ L, 39 := by
        apply sum_le_sum
        intro b hb
        have hu : d G B b ≤ 12 := (card_le_card (rowSub ..)).trans hn.le
        have hl : 2*d G J b ≤ J.card := (mem_filter.mp hb).2
        unfold q
        rw [adjustedForm sub]
        simp only [surcharge,hd,if_true]
        split_ifs <;> omega
      _ = _ := by simp
  have z : 2*(∑ b ∈ Y, q b) + vol G J Y ≤ Y.card * 39 := by
    unfold vol
    rw [mul_sum,← sum_add_distrib]
    calc
      _ ≤ ∑ _b ∈ Y, 39 := by
        apply sum_le_sum
        intro b hb
        have hu : d G J b ≤ J.card := card_le_card (rowSub ..)
        have hl := (inBig G B J b hb).2
        unfold q
        rw [adjustedForm sub]
        simp only [surcharge,hd,if_true]
        split_ifs <;> omega
      _ = _ := by simp
  have sz : Y.card + L.card + J.card = 12 := by
    simpa [Y,L,B,hn] using pieces G B J sub (fun _ => 1)
  have eq : (∑ b ∈ Y, q b) + (∑ b ∈ L, q b) = adjustedMerit G x J := by
    have p := pieces G B J sub q
    rw [sum_eq_zero (s:=J) (f:=q) (adjustedZero sub hi),add_zero] at p
    exact p
  have cr : edges G (R G x) ≤ vol G B L + vol G J Y := crossing G B J ht sub hi
  omega

end Split11
end
#print axioms Split11.adjustedForm
#print axioms Split11.adjustedZero
#print axioms Split11.capScalar
#print axioms Split11.adjustedCap
#print axioms Split11.capTwelve
#print axioms Split11.capThirteen
#print axioms Split11.exactLow
#print axioms Split11.chargeFive
