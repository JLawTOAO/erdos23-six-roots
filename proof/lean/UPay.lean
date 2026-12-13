-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import USym
import UColor
/-!
The universal loss-25 certificate. The coloring case uses the
six retained references and the two-unit penalty at an ordered hit.
The histogram case is a sum of products of consecutive integers.
Each rule is lifted separately to the same 153 exterior pairs.
-/
namespace U9.Eval
open Local Finset SimpleGraph
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def ruleScore (w : Fin 7 ↪ V) (r : ℕ) (S : S25) : ℤ :=
  if isCut r then colorScore G w r S
  else (cWeight r : ℤ) * U9.Eval.rounded (univ.map w) S (cK r)
    (fun x => (cVal r (links G w x) : ℤ))

lemma rule_nonneg (tf : G.CliqueFree 3) (hb : ¬SixRoots.Has G 6)
    (w : Fin 7 ↪ V) (r : ℕ) :
    0 ≤ ∑ S ∈ pairSamples (univ.map w), ruleScore G w r S := by
  by_cases h : isCut r = true
  · simp only [ruleScore, if_pos h]
    exact color_nonneg G tf hb w r
  simp only [ruleScore,if_neg h,← mul_sum]
  exact mul_nonneg (Int.natCast_nonneg _) (U9.Eval.rounded_nonneg (univ.map w)
    (by simp) _ (fun x => (cVal r (links G w x) : ℤ)))

lemma rule_eq {w : Fin 7 ↪ V} {t a b e r : ℕ} (hr : rowValid t a b e r = true)
    (hw : real7 G w t a b e) (hb : b < 32) (he : e < 2)
    (x y : V) (hx : x ∉ univ.map w) (hy : y ∉ univ.map w) (hxy : x ≠ y) :
    ruleScore G w r (insert x (insert y (univ.map w))) =
      cGain r (links G w x) (links G w y) (decide (G.Adj x y)).toNat := by
  cases h : isCut r with
  | true =>
    rw [ruleScore,if_pos h,cGain_cut h]
    exact color_eq G (by simpa only [rowValid,if_pos h] using hr) hw hb he x y hx hy hxy
  | false =>
    have hd : insert x (insert y (univ.map w)) \ univ.map w = ({x,y} : S25) := by
      ext i
      simp only [mem_sdiff,mem_insert,mem_singleton]
      grind
    rw [ruleScore,if_neg (by simp [h]),U9.Eval.rounded_pair hd hxy,cGain_poly h]
    rfl

noncomputable def pktScore (w : Fin 7 ↪ V) (p : ℕ) (S : S25) :=
  ∑ i ∈ range (nro p), ruleScore G w (cRow p i) S

lemma pkt_nonneg (tf : G.CliqueFree 3) (hb : ¬SixRoots.Has G 6) (w : Fin 7 ↪ V) (p : ℕ) :
    0 ≤ ∑ S ∈ pairSamples (univ.map w), pktScore G w p S := by
  unfold pktScore
  rw [sum_comm]
  exact sum_nonneg fun _ _ => rule_nonneg _ tf hb _ _

lemma pkt_eq {w : Fin 7 ↪ V} {t a b e : ℕ} (hw : real7 G w t a b e)
    (ht : t < 14) (ha : a < 32) (hb : b < 32) (he : e < 2)
    (x y : V) (hx : x ∉ univ.map w) (hy : y ∉ univ.map w) (hxy : x ≠ y) :
    pktScore G w (packet t a b e) (insert x (insert y (univ.map w))) =
      cNet (packet t a b e) (links G w x) (links G w y) (decide (G.Adj x y)).toNat := by
  rw [pktScore, cNet_eq]
  exact sum_congr rfl fun _ hi => rule_eq G (rules_valid ht ha hb he (mem_range.mp hi))
    hw hb he x y hx hy hxy

end U9.Eval
#print axioms U9.Eval.rule_nonneg
#print axioms U9.Eval.rule_eq
#print axioms U9.Eval.pkt_nonneg
#print axioms U9.Eval.pkt_eq
