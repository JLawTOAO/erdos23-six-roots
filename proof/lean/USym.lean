-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UValid
namespace U9.Eval
open Local Finset
lemma cNet_eq (p x y e : ℕ) :
    cNet p x y e = ∑ j ∈ range (nro p), cGain (cRow p j) x y e := by
  simp only [cNet, earned, owed, totalN_eq, ← Fin.sum_univ_eq_sum_range, cGain,
    sum_sub_distrib, Nat.cast_sum, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]

lemma ruleOK {t a b e : ℕ} (ht : t < 14) (ha : a < 32) (hb : b < 32) (he : e < 2) :
    packetOK t a b e = true := by
  have h := packetAll _ ht
  simp only [packetTest, eachBelow_iff] at h
  exact h _ ha _ hb _ he

lemma rules_valid {t a b e : ℕ} (ht : t < 14) (ha : a < 32) (hb : b < 32) (he : e < 2)
    {i : ℕ} (hi : i < nro (packet t a b e)) :
    rowValid t a b e (cRow (packet t a b e) i) = true := by
  have h := ruleOK ht ha hb he
  simp only [packetOK, Bool.and_eq_true, eachBelow_iff] at h
  exact h.1 _ hi

lemma matchList_eq {t i p q x y : ℕ} (ht : t < 14) (hi : i < 2) (hn : nro p = nro q)
    (hm : matchList t i p q = true)
    (hx : x < 128) (hy : y < 128) (e : ℕ) :
    cNet p x y e = cNet q (move7 t i x) (move7 t i y) e := by
  rw [cNet_eq, cNet_eq, ← hn]
  simp only [matchList, eachBelow_iff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  refine sum_bij' (fun j _ => forward p i j) (fun j _ => backward p i j) ?_ ?_ ?_ ?_ ?_
  · exact fun j hj => mem_range.mpr (hm j (mem_range.mp hj)).1.1.1.1
  · exact fun j hj => mem_range.mpr (hm j (mem_range.mp hj)).1.1.1.2
  · exact fun j hj => (hm j (mem_range.mp hj)).1.1.2
  · exact fun j hj => (hm j (mem_range.mp hj)).1.2
  · exact fun j hj => matchRow_eq ht hi (hm j (mem_range.mp hj)).2 hx hy e

lemma move7_eq (t i x u : ℕ) (hx : x < 32) :
    move7 t i (x + 32*u) = move t i x + 32*u := by
  rw [move7, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt hx, Nat.zero_add]

lemma packet_move {t i a b e x y u v : ℕ} (ht : t < 14) (hi : i < 2)
    (ha : a < 32) (hb : b < 32) (he : e < 2) (hx : x < 32) (hy : y < 32)
    (hu : u < 4) (hv : v < 4) (g : ℕ) :
    cNet (packet t a b e) (x+32*u) (y+32*v) g =
    cNet (packet t (move t i a) (move t i b) e) (move t i x+32*u) (move t i y+32*v) g := by
  have h := ruleOK ht ha hb he
  simp only [packetOK, Bool.and_eq_true, eachBelow_iff, beq_iff_eq] at h
  rw [← move7_eq _ _ _ _ hx, ← move7_eq _ _ _ _ hy]
  rcases h.2 _ hi with ⟨hn, hm⟩
  exact matchList_eq ht hi hn hm (by omega) (by omega) g

lemma packet_perm {t a b e x y u v : ℕ} (ht : t < 14) {p : Equiv.Perm (Fin 5)}
    (hp : auto (rootOf 5 t) p) (ha : a < 32) (hb : b < 32) (he : e < 2)
    (hx : x < 32) (hy : y < 32) (hu : u < 4) (hv : v < 4) (g : ℕ) :
    cNet (packet t a b e) (x+32*u) (y+32*v) g =
    cNet (packet t (permV p a) (permV p b) e) (permV p x+32*u) (permV p y+32*v) g := by
  rw [path_perm ht hp ha, path_perm ht hp hb, path_perm ht hp hx, path_perm ht hp hy]
  generalize pathWord t (permV p) = w
  generalize 10 = n
  induction n generalizing w a b x y with
  | zero => rfl
  | succ n ih =>
    rw [walk, walk, walk, walk]
    split
    · rfl
    refine (packet_move ht (Nat.mod_lt (w-1) (by decide)) ha hb he hx hy hu hv g).trans ?_
    exact ih (move_lt _ _ _) (move_lt _ _ _) (move_lt _ _ _) (move_lt _ _ _) _

end U9.Eval

#print axioms U9.Eval.cNet_eq
#print axioms U9.Eval.rules_valid
#print axioms U9.Eval.packet_perm
