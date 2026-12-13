-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UDef
import MaskPenalty
/-!
Six-reference cuts. The seven-coloring
interface and ordered counting conventions follow wcwishson's #269742
with a modified penalty. Scores now include the hit cost of omitting root 6.
That omitted root itself is also compared against the exterior vertices.
-/
namespace U9.Eval
open Local Finset SimpleGraph SixRoots.Mask
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def color7 (w : Fin 7 ↪ V) (r : ℕ) (v : V) : Bool :=
  if v ∈ univ.map w then decide (∃ i, w i = v ∧ (cColors r).testBit i.val = true)
  else cOutside r (links G w v)

lemma color7_in (w : Fin 7 ↪ V) (r : ℕ) (i : Fin 7) :
    color7 G w r (w i) = (cColors r).testBit i.val := by simp [color7]

lemma color7_out (w : Fin 7 ↪ V) (r : ℕ) (x : V) (hx : x ∉ univ.map w) :
    color7 G w r x = cOutside r (links G w x) := by rw [color7, if_neg hx]

def real7 (w : Fin 7 ↪ V) (t a b e : ℕ) :=
  ∀ i j, G.Adj (w i) (w j) ↔ cEdge t a b e i.val j.val = true

def kept (w : Fin 7 ↪ V) : S25 := (univ.map w).erase (w 6)

lemma kept_size (w : Fin 7 ↪ V) : (kept w).card = 6 := by
  rw [kept, card_erase_of_mem (mem_map_of_mem _ (mem_univ _)), card_map, card_univ,
    Fintype.card_fin]

lemma kept_out (w : Fin 7 ↪ V) (i : Fin 7) : w i ∉ kept w ↔ i = 6 := by
  simp [kept]

lemma kept_ext (w : Fin 7 ↪ V) {x : V} (hx : x ∉ univ.map w) : x ∉ kept w :=
  fun h => hx (mem_erase.mp h).2

lemma links_kept (w : Fin 7 ↪ V) (x : V) (i : ℕ) (hi : i < 6) :
    (links G w x % 64).testBit i =
      decide (G.Adj (w ⟨i, by omega⟩) x) := by
  change (links G w x % 2^6).testBit i = _
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  exact links_bit G w x ⟨i,by omega⟩

lemma same_kept (w : Fin 7 ↪ V) (x y : V) :
    (∀ z ∈ kept w, G.Adj x z ↔ G.Adj y z) ↔ links G w x % 64 = links G w y % 64 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 6
    · rw [links_kept G w x i hi, links_kept G w y i hi]
      let j : Fin 7 := ⟨i, by omega⟩
      have nj : j ≠ 6 := by
        intro he
        have bad : i = 6 := congrArg Fin.val he
        omega
      have hj : w j ∈ kept w := of_not_not fun z => nj ((kept_out w j).mp z)
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, decide_eq_true_eq]
      exact (G.adj_comm _ _).trans ((h _ hj).trans (G.adj_comm _ _))
    change (links G w x % 2^6).testBit i = (links G w y % 2^6).testBit i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_false hi] <;> rfl
  intro e z hz
  obtain ⟨i, _, rfl⟩ := mem_map.mp (mem_erase.mp hz).2
  have ne : i ≠ 6 := fun h => (kept_out w i).mpr h hz
  have hi : i.val < 6 := by omega
  have v := congrArg (fun n : ℕ => n.testBit i.val) e
  change (links G w x % 64).testBit i.val = (links G w y % 64).testBit i.val at v
  rw [links_kept G w x _ hi, links_kept G w y _ hi] at v
  rw [G.adj_comm x, G.adj_comm y]
  have q := Bool.eq_iff_iff.mp v
  rw [decide_eq_true_eq, decide_eq_true_eq] at q
  exact q

lemma omitted_word {w : Fin 7 ↪ V} {t a b e : ℕ}
    (hw : real7 G w t a b e) (hb : b < 32) (he : e < 2) :
    links G w (w 6) % 64 = b + 32*e := by
  have bits (i : ℕ) (hi : i < 6) : cEdge t a b e i 6 = (b+32*e).testBit i := by
    apply Bool.eq_iff_iff.mpr
    interval_cases i <;> norm_num [cEdge, Nat.testBit_eq_decide_div_mod_eq] <;> omega
  have h : b + 32*e < 64 := by omega
  conv_rhs => rw [← Nat.mod_eq_of_lt h]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · rw [links_kept G w _ _ hi]
    apply Bool.eq_iff_iff.mpr
    change decide (G.Adj (w ⟨i,by omega⟩) (w 6)) = true ↔
      ((b + 32*e) % 2^6).testBit i = true
    rw [decide_eq_true_eq, hw, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    exact iff_of_eq (congrArg (fun z => z = true) (bits i hi))
  change (links G w (w 6) % 2^6).testBit i = ((b + 32*e) % 2^6).testBit i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_false hi] <;> rfl

lemma inner_cost (w : Fin 7 ↪ V) (c : V → Bool) (i j : Fin 7) :
    penalized G (kept w) c 2 (w i) (w j) = cost7 G c (w i) (w j) := by
  have n : ¬hit G (kept w) c (w i) (w j) := by
    intro h
    have a := (kept_out w i).mp h.1
    have b := (kept_out w j).mp h.2.1
    exact h.2.2.1 (congrArg (fun v => c (w v)) (a.trans b.symm))
  simp [penalized, charge, n, cost7]

lemma cut_inside {w : Fin 7 ↪ V} {t a b e r : ℕ} (hr : validCut t a b e r = true)
    (hw : real7 G w t a b e) :
    (∑ i ∈ univ.map w, ∑ j ∈ univ.map w, penalized G (kept w) (color7 G w r) 2 i j) =
      cInside r := by
  simp only [validCut, Bool.and_eq_true, beq_iff_eq] at hr
  rw [hr.1]
  unfold real7 at hw
  simp only [sum_map, inner_cost, cost7, color7_in, hw, sumN_eq, ← Fin.sum_univ_eq_sum_range,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

lemma hit_root {w : Fin 7 ↪ V} {t a b e : ℕ}
    (hw : real7 G w t a b e) (hb : b < 32) (he : e < 2)
    (c : V → Bool) (i : Fin 7) (x : V) (hx : x ∉ univ.map w) :
    hit G (kept w) c (w i) x ↔ i.val = 6 ∧ links G w x % 64 = b+32*e ∧ c (w i) ≠ c x := by
  simp only [hit, kept_out, kept_ext w hx, same_kept]
  by_cases j : i = 6
  · subst i
    rw [omitted_word G hw hb he, eq_comm (a:=b+32*e)]
    simp only [show (6 : Fin 7).val = 6 from rfl, true_and]
    tauto
  have v : i.val ≠ 6 := by omega
  simp [j,v]

lemma cut_attach {w : Fin 7 ↪ V} {t a b e r : ℕ}
    (hr : validCut t a b e r = true) (hw : real7 G w t a b e) (hb : b < 32) (he : e < 2)
    (x : V) (hx : x ∉ univ.map w) :
    (∑ i ∈ univ.map w, penalized G (kept w) (color7 G w r) 2 i x) = cAttach r (links G w x) := by
  simp only [validCut, Bool.and_eq_true, beq_iff_eq, eachBelow_iff, bne_iff_ne] at hr
  rw [hr.2 _ (links_lt G w x), sum_map, sumN_eq, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [penalized, charge, hit_root G hw hb he _ i x hx, color7_in, color7_out G w r x hx,
    Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, links_bit,
    decide_eq_true_eq, and_assoc, mul_ite, mul_one, mul_zero]

lemma cut_outer (w : Fin 7 ↪ V) (r : ℕ) (x y : V)
    (hx : x ∉ univ.map w) (hy : y ∉ univ.map w) :
    penalized G (kept w) (color7 G w r) 2 x y =
      cross r (links G w x) (links G w y) (decide (G.Adj x y)).toNat := by
  simp only [penalized, charge, hit, kept_ext w hx, kept_ext w hy, same_kept,
    color7_out G w r x hx, color7_out G w r y hy, cross, beq_iff_eq]
  by_cases eq : cOutside r (links G w x) = cOutside r (links G w y) <;>
    by_cases lm : links G w x % 64 = links G w y % 64 <;>
    by_cases ed : G.Adj x y <;> simp [eq, lm, ed]

noncomputable def colorScore (w : Fin 7 ↪ V) (r : ℕ) (S : S25) :=
  (cWeight r : ℤ) * pairScore (univ.map w) S (penalized G (kept w) (color7 G w r) 2) 26

lemma color_nonneg (tf : G.CliqueFree 3) (bad : ¬SixRoots.Has G 6)
    (w : Fin 7 ↪ V) (r : ℕ) :
    0 ≤ ∑ S ∈ pairSamples (univ.map w), colorScore G w r S := by
  unfold colorScore
  rw [← mul_sum]
  apply mul_nonneg (Int.natCast_nonneg _)
  exact universal_penalty G (kept w) (color7 G w r) tf bad (kept_size w)
    (R:=univ.map w) (by simp)

lemma color_eq {w : Fin 7 ↪ V} {t a b e r : ℕ} (hr : validCut t a b e r = true)
    (hw : real7 G w t a b e) (hb : b < 32) (he : e < 2)
    (x y : V) (hx : x ∉ univ.map w) (hy : y ∉ univ.map w) (hxy : x ≠ y) :
    colorScore G w r (insert x (insert y (univ.map w))) =
      cutGain r (links G w x) (links G w y) (decide (G.Adj x y)).toNat := by
  have hd : insert x (insert y (univ.map w)) \ univ.map w = ({x,y} : S25) := by
    ext i
    simp only [mem_sdiff, mem_insert, mem_singleton]
    grind
  rw [colorScore, pairScore, hd, cut_inside G hr hw, sum_pair hxy,
    cut_attach G hr hw hb he x hx, cut_attach G hr hw hb he y hy,
    sum_pair hxy, sum_pair hxy, sum_pair hxy, penalized_zero, penalized_zero,
    penalized_symm G _ _ _ y x, cut_outer G w r x y hx hy, cutGain, cPay]
  simp only [Nat.mul_eq, Nat.add_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

end U9.Eval
#print axioms U9.Eval.same_kept
#print axioms U9.Eval.omitted_word
#print axioms U9.Eval.cut_inside
#print axioms U9.Eval.cut_attach
#print axioms U9.Eval.cut_outer
#print axioms U9.Eval.color_nonneg
#print axioms U9.Eval.color_eq
