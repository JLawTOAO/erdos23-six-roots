-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @lastguru-net, Left to Solve #271492. See NOTICE.
import RootsPack
open SixDense
open scoped BigOperators Classical
open Finset

/- Form the Gram matrix using one signed positional encoding per input vector.
Bounding the total weight ensures that its offset entries never carry. -/

namespace Six89
variable {gate : ℤ → Prop}

abbrev ScaleData := List (ℕ × ℕ)

def vecWidth : ℕ := 14
def gramWidth : ℕ := 64
def vecCap : ℕ := 2 ^ (vecWidth-1)
def gramOffset : ℕ := 2 ^ (gramWidth-1)
def gramBase : ℕ := 2 ^ gramWidth

def vecEntry (u i : ℕ) : ℤ :=
  ((u / 2^(vecWidth*i) % (2*vecCap) : ℕ) : ℤ) - vecCap

def index4 (codes a b : ℕ) (e : Bool) : ℕ :=
  if a < 16 ∧ b < 16 then codes / 2^(8*(min a b + 16*max a b + 256*e.toNat)) % 256 else 0

def vector4 (codes u a b : ℕ) (e : Bool) : ℤ :=
  vecEntry u (index4 codes a b e)

lemma vector4_symm (codes u a b : ℕ) (e : Bool) :
    vector4 codes u a b e = vector4 codes u b a e := by
  unfold vector4 index4
  simp only [min_comm, max_comm, and_comm]

def gram (g : Array ℕ) (i j : ℕ) : ℤ :=
  ((g[i]! / 2^(gramWidth*j) % gramBase : ℕ) : ℤ) - gramOffset

def gramDot (i j : ℕ) : ScaleData → ℤ
  | [] => 0
  | (r,u) :: t => (r : ℤ) * (vecEntry u i * vecEntry u j) + gramDot i j t

def gramMass : ScaleData → ℕ
  | [] => 0
  | (r,_) :: t => r + gramMass t

def gramDigits (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, k => f k + (gramBase : ℤ) * gramDigits f n (k+1)

def gramRow (n i : ℕ) : ScaleData → ℤ
  | [] => gramDigits (fun _ => (gramOffset : ℤ)) n 0
  | (r,u) :: t => (r : ℤ) * vecEntry u i * gramDigits (vecEntry u) n 0 + gramRow n i t

def makeGram (n : ℕ) (w : ScaleData) : Array ℕ :=
  Array.ofFn (fun i : Fin n => (gramRow n i.val w).toNat)

def gramOK (g : Array ℕ) (w : ScaleData) : Bool :=
  decide (gramMass w * (vecCap*vecCap) < gramOffset) && (g == makeGram g.size w)

lemma vecEntry_bound (u i : ℕ) : (vecEntry u i).natAbs ≤ vecCap := by
  have h := Nat.mod_lt (u / 2^(vecWidth*i)) (show 0 < 2*vecCap by decide)
  unfold vecEntry
  omega

lemma gramDot_bound (w : ScaleData) (i j : ℕ) :
    (gramDot i j w).natAbs ≤ gramMass w * (vecCap*vecCap) := by
  induction w with
  | nil => simp [gramDot, gramMass]
  | cons q t ih =>
    obtain ⟨r,u⟩ := q
    rw [gramDot, gramMass, Nat.add_mul]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (vecEntry_bound u i) (vecEntry_bound u j))

lemma gramDigits_linear (a : ℤ) (f g : ℕ → ℤ) (n k : ℕ) :
    a * gramDigits f n k + gramDigits g n k =
      gramDigits (fun j => a * f j + g j) n k := by
  induction n generalizing k with
  | zero => simp [gramDigits]
  | succ n ih =>
    simp only [gramDigits, ← ih]
    ring

lemma gramRow_eq (n i : ℕ) (w : ScaleData) :
    gramRow n i w = gramDigits (fun j => gramDot i j w + gramOffset) n 0 := by
  induction w with
  | nil => simp [gramRow, gramDot]
  | cons q t ih =>
    obtain ⟨r,u⟩ := q
    rw [gramRow, ih, gramDigits_linear]
    simp only [gramDot, mul_assoc, add_assoc]

lemma gramDigits_pos (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i) (n k : ℕ) :
    0 ≤ gramDigits f n k := by
  induction n generalizing k with
  | zero => exact le_rfl
  | succ n ih =>
    rw [gramDigits]
    exact add_nonneg (hf _) (mul_nonneg (by positivity) (ih _))

lemma gramDigit (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i ∧ f i < (gramBase : ℤ))
    (n k j : ℕ) (hj : j < n) :
    (((gramDigits f n k).toNat / gramBase ^ j % gramBase : ℕ) : ℤ) = f (k+j) := by
  induction n generalizing k j with
  | zero => omega
  | succ n ih =>
    have pos := gramDigits_pos f (fun i => (hf i).1) n (k+1)
    have small : (f k).toNat < gramBase := (Int.toNat_lt (hf k).1).mpr (hf k).2
    rw [gramDigits, Int.toNat_add (hf k).1 (mul_nonneg (by positivity) pos),
      Int.toNat_mul (by positivity) pos, Int.toNat_natCast]
    cases j with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small,
        Int.toNat_of_nonneg (hf k).1, Nat.add_zero]
    | succ j =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < gramBase), Nat.div_eq_of_lt small, zero_add,
        ih (k+1) j (by omega), show k+1+j = k+j.succ by omega]

lemma gram_checked {g : Array ℕ} {w : ScaleData} (ok : gramOK g w = true)
    {i j : ℕ} (hi : i < g.size) (hj : j < g.size) :
    gram g i j = gramDot i j w := by
  simp only [gramOK, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at ok
  have eq : g[i]! = (makeGram g.size w)[i]! := congrArg (fun z : Array ℕ => z[i]!) ok.2
  have bound (v : ℕ) : 0 ≤ gramDot i v w + (gramOffset : ℤ) ∧
      gramDot i v w + (gramOffset : ℤ) < (gramBase : ℤ) := by
    have h := (gramDot_bound w i v).trans_lt ok.1
    have h' : gramBase = 2 * gramOffset := by decide
    omega
  unfold gram
  rw [eq, getElem!_pos _ _ (by simpa only [makeGram, Array.size_ofFn] using hi)]
  unfold makeGram
  rw [Array.getElem_ofFn, gramRow_eq, Nat.pow_mul]
  change (((gramDigits _ g.size 0).toNat / gramBase ^ j % gramBase : ℕ) : ℤ) - gramOffset = _
  rw [gramDigit _ bound g.size 0 j hj, zero_add, add_sub_cancel_right]
def fastDouble (codes : ℕ) (g : Array ℕ) (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) : ℤ :=
  let i := index4 codes a b e
  342 * gram g i (index4 codes (x%16) (y%16) h) +
    38 * (gram g i (index4 codes a (x%16) (fastBit x 4)) +
          gram g i (index4 codes b (x%16) (fastBit x 5))) + 2 * gram g i i

lemma fastDouble_eq {g : Array ℕ} {w : ScaleData} (ok : gramOK g w = true)
    (codes : ℕ) (hi : ∀ a b e, index4 codes a b e < g.size)
    (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) :
    fastDouble codes g a b e x y h =
      (w.map (fun q => (q.1 : ℤ) * doubleScore (vector4 codes q.2) a b e x y h)).sum := by
  simp only [fastDouble, gram_checked ok (hi _ _ _) (hi _ _ _)]
  clear ok
  induction w with
  | nil => simp [gramDot]
  | cons q t ih =>
    obtain ⟨r,u⟩ := q
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [gramDot, doubleScore, vector4]
    ring

end Six89

/- Classify extensions with arbitrary integer weights. -/
namespace Six89
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def reroute (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) : List (ℕ × ℤ) :=
  (useMasks js i).flatMap fun a => (useMasks js i).flatMap fun b =>
    (options a b).map fun e => (octType js ks i a b e, f a b e)

lemma reroute_eq {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (i : Fin cr6.size) (f : ℕ → ℕ → Bool → ℤ) :
    evalCounts (fun p => p.2 * freq G arr p.1) (reroute js ks i f) =
    ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      f a b e * copies G (pattern (colex 6 cr6[i]) a b e) := by
  rw [reroute,eval_flatMap]
  refine eval_masks_eq js i _ _ ?_ ?_
  · intro a ha ia
    rw [eval_flatMap]
    refine eval_masks_eq js i _ _ ?_ ?_
    · intro b hb ib
      rw [evalCounts,List.map_map]
      refine eval_options a b _ _ ?_ ?_
      · intro e he
        have h := type_sound h₇ h₈ bound i ha hb e ia ib he
        simp only [Function.comp_apply,freq,if_pos h.1]
        exact congrArg (fun n => f a b e * n) (copies_reindex G h.2).symm
      · intro h
        rw [copies_bad G tf (fun p => h ((pattern_legal _ ha hb p).2.2 rfl)),mul_zero]
    · intro b hb ib
      refine sum_eq_zero fun e _ => ?_
      rw [copies_bad G tf (fun p => ib ((h₇ i b hb).1.mpr (pattern_legal _ ha hb p).2.1)),mul_zero]
  · intro a ha ia
    refine sum_eq_zero fun b hb => sum_eq_zero fun e _ => ?_
    rw [copies_bad G tf (fun p => ia ((h₇ i a ha).1.mpr
      (pattern_legal _ ha (mem_range.mp hb) p).1)),mul_zero]

end Six89

/- The two outside vertices can be exchanged without changing the number
of labeled copies. Compute the graph type once for each unordered mask pair
and combine the two weights before packing the coefficients. -/
namespace Six89
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def symweight (f : ℕ → ℕ → Bool → ℤ) (a b : ℕ) (e : Bool) : ℤ :=
  if a = b then f a b e else f a b e + f b a e

def symrow (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) (a : ℕ) :
    List (ℕ × ℤ) :=
  ((useMasks js i).filter (fun b => decide (a ≤ b))).flatMap fun b =>
    (options a b).map fun e => (octType js ks i a b e, symweight f a b e)

def symroute (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) : List (ℕ × ℤ) :=
  (useMasks js i).flatMap (symrow js ks i f)

def sympack (bits : ℕ) (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) : ℤ × ℕ :=
  foldPack (fun a => pack bits (symrow js ks i f a)) (useMasks js i)

lemma sympack_eq (bits : ℕ) (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) :
    pack bits (symroute js ks i f) = sympack bits js ks i f :=
  pack_flatMap _ _ _

lemma symcopies (G : SimpleGraph (Fin 25)) (R : Mat 6) (a b : ℕ) (e : Bool) :
    copies G (pattern R a b e) = copies G (pattern R b a e) := by
  let p := Equiv.swap (6 : Fin 8) 7
  have fix (k : Fin 6) : p k.castSucc.castSucc = k.castSucc.castSucc := by
    fin_cases k <;> rfl
  have x : p (Fin.last 7) = (Fin.last 6).castSucc := rfl
  have y : p (Fin.last 6).castSucc = Fin.last 7 := rfl
  refine copies_reindex G ⟨p, ?_⟩
  funext i j
  refine Fin.lastCases ?_ (fun u => Fin.lastCases ?_ (fun i => ?_) u) i <;>
    refine Fin.lastCases ?_ (fun v => Fin.lastCases ?_ (fun j => ?_) v) j <;>
    simp only [on, x, y, fix, pattern, newVertex_org_org, newVertex_org_last,
      newVertex_last_org, newVertex_last_last, Fin.lastCases_castSucc, Fin.lastCases_last]

lemma symweight_sum (G : SimpleGraph (Fin 25)) (R : Mat 6) (f : ℕ → ℕ → Bool → ℤ) :
    (∑ a ∈ range 64, ∑ b ∈ range 64, if a ≤ b then
      ∑ e : Bool, symweight f a b e * copies G (pattern R a b e) else 0) =
    ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool, f a b e * copies G (pattern R a b e) := by
  let F (a b : ℕ) := ∑ e : Bool, f a b e * copies G (pattern R a b e)
  let H (a b : ℕ) := if a ≤ b then
    ∑ e : Bool, symweight f a b e * copies G (pattern R a b e) else 0
  have pair (a b : ℕ) : H a b + H b a = F a b + F b a := by
    rcases lt_trichotomy a b with h|h|h
    · simp only [H, F, if_pos h.le, if_neg (not_le_of_gt h), add_zero, symweight,
        if_neg h.ne, add_mul, sum_add_distrib, symcopies G R b a]
    · subst b
      simp only [H, F, le_refl, if_true, symweight]
    · simp only [H, F, if_pos h.le, if_neg (not_le_of_gt h), zero_add, symweight,
        if_neg h.ne, add_mul, sum_add_distrib, symcopies G R a b]
      exact add_comm _ _
  have both := sum_congr (s₁ := range 64) rfl (fun a _ =>
    sum_congr (s₁ := range 64) rfl (fun b _ => pair a b))
  simp only [sum_add_distrib] at both
  rw [sum_comm (f := fun a b => H b a), sum_comm (f := fun a b => F b a)] at both
  change (∑ a ∈ range 64, ∑ b ∈ range 64, H a b) = ∑ a ∈ range 64, ∑ b ∈ range 64, F a b
  omega

lemma symfilter (g : ℕ → ℤ) (a : ℕ) (L : List ℕ) :
    evalCounts g (L.filter (fun b => decide (a ≤ b))) =
      evalCounts (fun b => if a ≤ b then g b else 0) L := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    unfold evalCounts at *
    by_cases h : a ≤ b <;> simp [h, ih]

lemma symroute_eq {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (i : Fin cr6.size) (f : ℕ → ℕ → Bool → ℤ) :
    evalCounts (fun p => p.2 * freq G arr p.1) (symroute js ks i f) =
    ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      f a b e * copies G (pattern (colex 6 cr6[i]) a b e) := by
  rw [← symweight_sum, symroute, eval_flatMap]
  refine eval_masks_eq js i _ _ ?_ ?_
  · intro a ha ia
    rw [symrow, eval_flatMap, symfilter]
    refine eval_masks_eq js i _ _ ?_ ?_
    · intro b hb ib
      by_cases hle : a ≤ b
      · rw [if_pos hle, if_pos hle, evalCounts, List.map_map]
        refine eval_options a b _ _ ?_ ?_
        · intro e he
          have h := type_sound h₇ h₈ bound i ha hb e ia ib he
          simp only [Function.comp_apply, freq, if_pos h.1]
          exact congrArg (fun n => symweight f a b e * n) (copies_reindex G h.2).symm
        · intro h
          rw [copies_bad G tf (fun p => h ((pattern_legal _ ha hb p).2.2 rfl)),mul_zero]
      · simp [hle]
    · intro b hb ib
      split
      · refine sum_eq_zero fun e _ => ?_
        rw [copies_bad G tf (fun p => ib ((h₇ i b hb).1.mpr (pattern_legal _ ha hb p).2.1)),mul_zero]
      · rfl
  · intro a ha ia
    refine sum_eq_zero fun b hb => ?_
    split
    · refine sum_eq_zero fun e _ => ?_
      rw [copies_bad G tf (fun p => ia ((h₇ i a ha).1.mpr
        (pattern_legal _ ha (mem_range.mp hb) p).1)),mul_zero]
    · rfl

end Six89

/- Symmetries of a four-vertex root. The same change of sign occurs in
both factors of the square and thus leaves the contribution unchanged. -/
namespace Six89
variable {gate : ℤ → Prop}
open Finset

noncomputable def bareBill (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (a b : ℕ) (e : Bool) : ℤ :=
  ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
    doubleScore Z a b e x y h * copies G (pattern (pat4 R a b e) x y h)

def roll (p : Fin 4 → Fin 4) (x : ℕ) := traceCode (fun i => fastBit x (p i))

lemma roll_bits (p : Fin 4 → Fin 4) (a : ℕ) (i : Fin 4) :
    fastBit (roll p a) i = fastBit a (p i) :=
  (fastBit_eq _ _).trans (traceCode_testBit _ i)

lemma roll_pat4 (p : Equiv.Perm (Fin 4)) (R : Mat 4) (a b : ℕ) (e : Bool) :
    on (pat4 R a b e) (freezeLast (freezeLast p)) =
      pat4 (on R p) (roll p a) (roll p b) e := by
  unfold pat4
  rw [on_freezeLast, on_freezeLast]
  simp only [roll_bits]
  apply congrArg (newVertex _)
  funext i
  refine Fin.lastCases ?_ (fun u => ?_) i <;>
    simp only [Function.comp_apply, freezeLast, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma roll_low (p : Equiv.Perm (Fin 4)) (x : ℕ) :
    reorder (freezeLast (freezeLast p)) x % 16 = roll p (x % 16) := by
  have bit (a : ℕ) (i : Fin 4) : fastBit (a % 16) i = fastBit a i := by
    rw [fastBit_eq, fastBit_eq]
    change (a % 2^4).testBit i = _
    rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
  apply fourBits (Nat.mod_lt _ (by decide)) (traceCode_lt _)
  intro i
  rw [bit, roll_bits, bit]
  have eq := reorder_bits (freezeLast (freezeLast p)) x i.castSucc.castSucc
  simp only [freezeLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc] at eq
  exact eq

lemma double_roll (Z : ℕ → ℕ → Bool → ℤ) (p : Equiv.Perm (Fin 4))
    (hs : ∃ s : ℤ, s*s=1 ∧ ∀ x < 16, ∀ y < 16, ∀ h, Z (roll p x) (roll p y) h = s * Z x y h)
    {a b : ℕ} (ha : a < 16) (hb : b < 16) (e : Bool) (x y : ℕ) (h : Bool) :
    doubleScore Z (roll p a) (roll p b) e (reorder (freezeLast (freezeLast p)) x)
      (reorder (freezeLast (freezeLast p)) y) h = doubleScore Z a b e x y h := by
  obtain ⟨s, sq, hz⟩ := hs
  have bit (i : Fin 6) (hi : freezeLast (freezeLast p) i = i) :
      fastBit (reorder (freezeLast (freezeLast p)) x) i = fastBit x i := by
    rw [reorder_bits, hi]
  have h4 := bit (Fin.last 4).castSucc (by
    simp only [freezeLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Fin.lastCases_last])
  have h5 := bit (Fin.last 5) (by
    simp only [freezeLast, Equiv.coe_fn_mk, Fin.lastCases_last])
  have hx : x % 16 < 16 := Nat.mod_lt _ (by decide)
  have hy : y % 16 < 16 := Nat.mod_lt _ (by decide)
  unfold doubleScore
  rw [roll_low, roll_low, show fastBit _ 4 = fastBit x 4 from h4, show fastBit _ 5 = fastBit x 5 from h5,
    hz a ha b hb, hz _ hx _ hy, hz a ha _ hx, hz b hb _ hx]
  calc
    _ = (s*s) * (Z a b e * (342 * Z (x%16) (y%16) h + 38 * (Z a (x%16) (fastBit x 4) +
        Z b (x%16) (fastBit x 5)) + 2 * Z a b e)) := by ring
    _ = _ := by rw [sq, one_mul]

lemma bareBill_roll (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (p : Equiv.Perm (Fin 4)) (hr : on R p = R)
    (hs : ∃ s : ℤ, s*s=1 ∧ ∀ x < 16, ∀ y < 16, ∀ h, Z (roll p x) (roll p y) h = s * Z x y h)
    {a b : ℕ} (ha : a < 16) (hb : b < 16) (e : Bool) :
    bareBill G R Z a b e = bareBill G R Z (roll p a) (roll p b) e := by
  have eq := change_root G (freezeLast (freezeLast p)) (pat4 R a b e)
    (doubleScore Z (roll p a) (roll p b) e)
  simp only [roll_pat4, hr, double_roll Z p hs ha hb] at eq
  exact eq.symm

lemma bareBill_swap (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (sym : ∀ a b e, Z a b e = Z b a e) (a b : ℕ) (e : Bool) :
    bareBill G R Z a b e = bareBill G R Z b a e := by
  have eq := change_root G swap45 (pat4 R b a e) (doubleScore Z a b e)
  simp only [swap45_pat4, double_swap Z sym] at eq
  exact eq

end Six89

/- Initial six-vertex labelings for the pair inequalities. -/
namespace Six89
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

abbrev Key := ℕ × ℕ × Bool

def keyList (c : ℕ) : List Key :=
  (List.range 16).flatMap fun a => (List.range 16).flatMap fun b =>
    ([true,false].filter fun e => decide (a ≤ b ∧ index4 c a b e ≠ 0)).map fun e => (a,b,e)

def flagPerm (c : ℕ) (ps : Array ℕ) (k : Key) : ℕ :=
  ps[index4 c k.1 k.2.1 k.2.2]!

def fits (r c : ℕ) (ps : Array ℕ) (k : Key) : Bool :=
  let j := flagPerm c ps k
  let t := targetAt 6 j
  let R := pat4 (colex 4 r) k.1 k.2.1 k.2.2
  let P := on (colex 6 cr6[t]!) (imageAt (n := 6) j)
  (t < cr6.size) && injTest (imageAt (n := 6) j) &&
    (List.finRange 6).all (fun u => (List.finRange 6).all fun v => P u v == R u v)

def pairCost (c : ℕ) (g : Array ℕ) (k : Key) (x y : ℕ) (h : Bool) : ℤ :=
  orient k.1 k.2.1 * fastDouble c g k.1 k.2.1 k.2.2 x y h

end Six89

/- Sum the verified pair terms against the induced graph counts. -/
namespace Six89
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def keyOK (c : ℕ) (g : Array ℕ) (w : ScaleData) : Bool :=
  (0 < g.size) && w.all (fun p => vecEntry p.2 0 == 0) &&
  scan (fun a => scan (fun b =>
    (index4 c a b true < g.size) && (index4 c a b false < g.size)) 0 16) 0 16

lemma indexBound {c : ℕ} {g : Array ℕ} {w : ScaleData} (ok : keyOK c g w = true)
    (a b : ℕ) (e : Bool) : index4 c a b e < g.size := by
  simp only [keyOK,Bool.and_eq_true_iff,decide_eq_true_eq,scan,List.all_eq_true,List.mem_range,
    zero_add] at ok
  by_cases h : a < 16 ∧ b < 16
  · cases e
    · exact (ok.2 a h.1 b h.2).2
    · exact (ok.2 a h.1 b h.2).1
  · rw [index4,if_neg h]
    exact ok.1.1

noncomputable def bill (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (k : Key) : ℤ :=
  ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
      pairCost c g k x y h * copies G (pattern (pat4 (colex 4 r) k.1 k.2.1 k.2.2) x y h)

lemma bill_total (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true) :
    0 ≤ ∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool, bill G r c g (a,b,e) := by
  simp only [bill,pairCost,fastDouble_eq hg c (indexBound hk)]
  clear hk hg
  induction w with
  | nil => simp
  | cons q w ih =>
    have h := mul_nonneg (Int.natCast_nonneg q.1)
      (double_half G (colex 4 r) (vector4 c q.2) (vector4_symm c q.2))
    simp only [List.map_cons,List.sum_cons,mul_add,add_mul,sum_add_distrib]
    apply add_nonneg _ ih
    simp only [mul_sum] at h
    refine le_trans h (le_of_eq ?_)
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun e _ =>
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun h _ => ?_
    ring

lemma bill_keys (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true) :
    0 ≤ evalCounts (bill G r c g) (keyList c) := by
  refine (bill_total G r c g w hk hg).trans (le_of_eq (Eq.symm ?_))
  have hz : ∀ q ∈ w, vecEntry q.2 0 = 0 := by
    simp only [keyOK,Bool.and_eq_true_iff,List.all_eq_true,beq_iff_eq] at hk
    exact hk.1.2
  have zero (a b : ℕ) (e : Bool) (bad : ¬ (a ≤ b ∧ index4 c a b e ≠ 0)) :
      bill G r c g (a,b,e) = 0 := by
    unfold bill
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun h _ => ?_
    by_cases hab : a ≤ b
    · have h0 : index4 c a b e = 0 := by grind
      have z (q : ℕ × ℕ) (hq : q ∈ w) :
          (q.1 : ℤ) * doubleScore (vector4 c q.2) a b e x y h = 0 := by
        simp [doubleScore,vector4,h0,hz q hq]
      have em := List.map_congr_left (l := w) z
      simp only [pairCost,fastDouble_eq hg c (indexBound hk),em,List.map_const',
        List.sum_replicate_int,mul_zero,zero_mul]
    · have ha : ¬a < b := fun h => hab h.le
      simp [pairCost,orient,ha,ne_of_gt (lt_of_not_ge hab)]
  have sum16 (f : ℕ → ℤ) : evalCounts f (List.range 16) = ∑ a ∈ range 16, f a := by
    rw [evalCounts,← List.sum_toFinset f List.nodup_range,List.toFinset_range]
  rw [keyList,eval_flatMap,sum16]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_flatMap,sum16]
  refine sum_congr rfl fun b _ => ?_
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  by_cases h : a ≤ b ∧ index4 c a b true ≠ 0 <;>
    by_cases k : a ≤ b ∧ index4 c a b false ≠ 0
  · simp only [if_pos h,if_pos k]; simp [evalCounts]
  · simp only [if_pos h,if_neg k]; simp [evalCounts,zero a b false k]
  · simp only [if_neg h,if_pos k]; simp [evalCounts,zero a b true h]
  · simp only [if_neg h,if_neg k]; simp [evalCounts,zero a b true h,zero a b false k]

end Six89

/- Certify relabelings by checking how they act on the packed vector indices. -/
namespace Six89
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

abbrev RootAct := ℕ × ℕ

def rperm (d : RootAct) := imageAt (n := 4) d.1

def actSlot (d : RootAct) (i : ℕ) := d.2 / 2^(8*i) % 256

def checkAct (r c n : ℕ) (w : ScaleData) (d : RootAct) : Bool :=
  let p := rperm d
  let R := colex 4 r
  let test (x y : ℕ) (e : Bool) :=
    index4 c (roll p x) (roll p y) e == actSlot d (index4 c x y e)
  injTest p &&
    (List.finRange 4).all (fun u => (List.finRange 4).all fun v => R (p u) (p v) == R u v) &&
    scan (fun x => scan (fun y => test x y false && test x y true) 0 16) 0 16 &&
    w.all (fun q => [1,-1].any fun s : ℤ =>
      scan (fun i => vecEntry q.2 (actSlot d i) == s * vecEntry q.2 i) 0 n)

def moveKey (k : Key) (d : RootAct) : Key :=
  let a := roll (rperm d) k.1
  let b := roll (rperm d) k.2.1
  (min a b, max a b, k.2.2)

def orbitKeys (D : List RootAct) (k : Key) : List Key :=
  (k :: D.map (moveKey k)).eraseDups

def orbitOK (D : List RootAct) (k : Key) : Bool :=
  decide (k.1 < 16 ∧ k.2.1 < 16) &&
    (orbitKeys D k).all (fun j => orient j.1 j.2.1 == orient k.1 k.2.1)

lemma act_sound (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (d : RootAct) (hd : checkAct r c g.size w d = true)
    (q : ℕ × ℕ) (hq : q ∈ w) (a b : ℕ) (ha : a < 16) (hb : b < 16) (e : Bool) :
    let k := moveKey (a,b,e) d
    let B := bareBill G (colex 4 r) (vector4 c q.2)
    B a b e = B k.1 k.2.1 k.2.2 := by
  simp only [checkAct,Bool.and_eq_true_iff,List.all_eq_true,List.mem_finRange,forall_const,
    beq_iff_eq,scan,List.mem_range,zero_add,List.any_eq_true] at hd
  let p := Equiv.ofBijective (rperm d)
    ⟨injTest_sound hd.1.1.1,Finite.surjective_of_injective (injTest_sound hd.1.1.1)⟩
  have hr : on (colex 4 r) p = colex 4 r := funext fun u => funext (hd.1.1.2 u)
  have he : ∃ s : ℤ, s*s=1 ∧ ∀ x < 16, ∀ y < 16, ∀ h,
      vector4 c q.2 (roll p x) (roll p y) h = s * vector4 c q.2 x y h := by
    obtain ⟨s,hs,eq⟩ := hd.2 q hq
    refine ⟨s, ?_, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> decide
    intro x hx y hy h
    have hh : index4 c (roll p x) (roll p y) h = actSlot d (index4 c x y h) := by
      cases h
      · exact (hd.1.2 x hx y hy).1
      · exact (hd.1.2 x hx y hy).2
    rw [vector4, hh]
    exact eq _ (indexBound hk x y h)
  refine (bareBill_roll G _ _ p hr he ha hb e).trans ?_
  dsimp only [moveKey]
  rcases le_total (roll (rperm d) a) (roll (rperm d) b) with h|h
  · rw [min_eq_left h,max_eq_right h]; rfl
  · rw [min_eq_right h,max_eq_left h]
    exact bareBill_swap G _ _ (vector4_symm _ _) _ _ _

end Six89

namespace Six89
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def flagRows (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (D : List RootAct) (k : Key) : List (ℕ × ℤ) :=
  let j := flagPerm c ps k
  symroute js ks (targetAt 6 j) (fun x y h => (orbitKeys D k).length * pairCost c g k (shuffle j x) (shuffle j y) h)

lemma flag_sum {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (r c : ℕ) (ps g : Array ℕ) (D : List RootAct) (k : Key) (ok : fits r c ps k = true) :
    evalCounts (fun p => p.2 * freq G arr p.1) (flagRows js ks c ps g D k) =
    (orbitKeys D k).length * bill G r c g k := by
  simp only [bill,mul_sum,← mul_assoc]
  simp only [fits,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const,beq_iff_eq] at ok
  let j := flagPerm c ps k
  let i : Fin cr6.size := ⟨targetAt 6 j,ok.1.1⟩
  let p := Equiv.ofBijective (imageAt (n := 6) j)
    ⟨injTest_sound ok.1.2,Finite.surjective_of_injective (injTest_sound ok.1.2)⟩
  have he : on (colex 6 cr6[i]) p = pat4 (colex 4 r) k.1 k.2.1 k.2.2 := by
    have e : on (colex 6 cr6[targetAt 6 j]!) p = pat4 (colex 4 r) k.1 k.2.1 k.2.2 :=
      funext fun u => funext (ok.2 u)
    rw [getElem!_pos cr6 _ ok.1.1] at e
    exact e
  rw [← he,change_root]
  have h := symroute_eq h₇ h₈ bound G tf i (fun x y h => (orbitKeys D k).length * pairCost c g k (shuffle j x) (shuffle j y) h)
  have hs : reorder p = shuffle j := funext (reorder_fast j)
  simp only [hs]
  exact h

end Six89

namespace Six89
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def flagPack (bits : ℕ) (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (D : List RootAct)
    (L : List Key) : ℤ × ℕ :=
  foldPack (fun k =>
    let j := flagPerm c ps k
    sympack bits js ks (targetAt 6 j) (fun x y h =>
      (orbitKeys D k).length * pairCost c g k (shuffle j x) (shuffle j y) h)) L

lemma flagPack_eq (bits : ℕ) (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (D : List RootAct)
    (L : List Key) :
    pack bits (L.flatMap (flagRows js ks c ps g D)) = flagPack bits js ks c ps g D L := by
  rw [pack_flatMap]
  unfold flagPack
  apply congrArg (fun f => foldPack f L)
  funext k
  exact sympack_eq _ _ _ _ _

lemma combine_flags {bits : ℕ} {js ks ps g : Array ℕ} {c : ℕ} {D : List RootAct}
    {a b : List Key} {u v : ℤ × ℕ}
    (hu : flagPack bits js ks c ps g D a = u) (hv : flagPack bits js ks c ps g D b = v) :
    flagPack bits js ks c ps g D (a ++ b) = packAdd u v := by
  rw [← flagPack_eq, ← hu, ← hv, ← flagPack_eq, ← flagPack_eq, List.flatMap_append, pack_append]

end Six89

/- Each representative contributes with multiplicity equal to its orbit size. -/
namespace Six89
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

lemma split_bill (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true) (k : Key) :
    bill G r c g k = orient k.1 k.2.1 *
      (w.map fun q => (q.1 : ℤ) * bareBill G (colex 4 r) (vector4 c q.2) k.1 k.2.1 k.2.2).sum := by
  simp only [bill,pairCost,fastDouble_eq hg c (indexBound hk)]
  clear hg hk
  induction w with
  | nil => simp
  | cons q w ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,add_mul,sum_add_distrib,ih]
    simp only [bareBill,mul_sum,mul_assoc]

lemma orbit_bill (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true)
    (D : List RootAct) (hd : D.all (checkAct r c g.size w) = true)
    (k : Key) (ho : orbitOK D k = true) :
    evalCounts (bill G r c g) (orbitKeys D k) = (orbitKeys D k).length * bill G r c g k := by
  have eq (j : Key) (hj : j ∈ orbitKeys D k) : bill G r c g j = bill G r c g k := by
    simp only [orbitOK,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ho
    rw [split_bill G r c g w hk hg j, split_bill G r c g w hk hg k,ho.2 j hj]
    congr 2
    apply List.map_congr_left
    intro q hq
    simp only [orbitKeys,List.mem_eraseDups,List.mem_cons,List.mem_map] at hj
    rcases hj with rfl|⟨d,hmem,rfl⟩
    · rfl
    · exact congrArg (fun n => (q.1 : ℤ) * n)
        (act_sound G r c g w hk d (List.all_eq_true.mp hd d hmem) q hq
          k.1 k.2.1 ho.1.1 ho.1.2 k.2.2).symm
  rw [evalCounts, List.map_congr_left eq, List.map_const', List.sum_replicate_int]

end Six89

/- Add independent inequalities by concatenating their coefficient lists. -/
namespace Six89
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def entries (js ks : Array ℕ) (B : List (Bundle gate)) : List (ℕ × ℤ) :=
  B.flatMap fun p => symroute js ks p.1 (fun a b e => tally (colex 6 cr6[p.1]) a b e p.2)

def partialPack (bits : ℕ) (js ks : Array ℕ) (B : List (Bundle gate)) : ℤ × ℕ :=
  foldPack (fun p => sympack bits js ks p.1 (fun a b e => tally (colex 6 cr6[p.1]) a b e p.2)) B

lemma pack_entries (bits : ℕ) (js ks : Array ℕ) (B : List (Bundle gate)) :
    pack bits (entries js ks B) = partialPack bits js ks B := by
  simp only [entries,partialPack,pack_flatMap,sympack_eq]

def Certified (gate : ℤ → Prop) (bits : ℕ) (arr : Array ℕ) (v : ℤ × ℕ) : Prop :=
  ∃ L, pack bits L = v ∧ ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    gate (edges G) → (∀ c, UsesSix G c → 52 ≤ loss G c) →
    0 ≤ evalCounts (fun p => p.2 * freq G arr p.1) L

lemma Certified.add {bits : ℕ} {arr : Array ℕ} {v u : ℤ × ℕ}
    (hv : Certified gate bits arr v) (hu : Certified gate bits arr u) :
    Certified gate bits arr (packAdd v u) := by
  obtain ⟨L, rfl, h⟩ := hv
  obtain ⟨K, rfl, j⟩ := hu
  refine ⟨L ++ K,pack_append _ _ _,fun G tf high no => ?_⟩
  rw [evalCounts,List.map_append,List.sum_append]
  exact add_nonneg (h G tf high no) (j G tf high no)

lemma simple_cert {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    {bits : ℕ} {B : List (Bundle gate)} {v : ℤ × ℕ} (h : partialPack bits js ks B = v) :
    Certified gate bits arr v := by
  refine ⟨entries js ks B,(pack_entries _ _ _ _).trans h,fun G tf high no => ?_⟩
  clear h
  rw [entries,eval_flatMap]
  induction B with
  | nil => exact le_rfl
  | cons q qs ih =>
    apply add_nonneg _ ih
    dsimp only
    rw [symroute_eq h₇ h₈ bound G tf q.1]
    exact weighted_nonneg G high no _ _

lemma pair_cert {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (r : ℕ) {c : ℕ} {ps g : Array ℕ} {w : ScaleData} {D : List RootAct} {K : List Key}
    (hk : keyOK c g w = true) (hg : gramOK g w = true)
    (hd : D.all (checkAct r c g.size w) = true)
    (he : (K.flatMap (orbitKeys D)).Perm (keyList c))
    (ho : K.all (orbitOK D) = true) (hf : K.all (fits r c ps) = true)
    {bits : ℕ} {v : ℤ × ℕ} (h : flagPack bits js ks c ps g D K = v) :
    Certified gate bits arr v := by
  refine ⟨K.flatMap (flagRows js ks c ps g D),(flagPack_eq _ _ _ _ _ _ _ _).trans h,
    fun G tf _ _ => ?_⟩
  have b : 0 ≤ evalCounts (bill G r c g) (K.flatMap (orbitKeys D)) :=
    (bill_keys G r c g w hk hg).trans (le_of_eq (he.map _).sum_eq.symm)
  rw [eval_flatMap] at b ⊢
  apply b.trans
  apply le_of_eq
  apply congrArg List.sum
  refine List.map_congr_left fun k hmem => ?_
  rw [orbit_bill G r c g w hk hg D hd k (List.all_eq_true.mp ho k hmem)]
  exact (flag_sum h₇ h₈ bound G tf r c ps g D k (List.all_eq_true.mp hf k hmem)).symm

lemma conclude {arr : Array ℕ} {bits : ℕ} {v : ℤ × ℕ}
    (cover : ∀ A : Mat 8, Good A → ∃ i : Fin arr.size, Reindex A (colex 8 arr[i]))
    (cert : Certified gate bits arr v) (ok : packCheck bits arr.size v = true) :
    Solves gate := by
  intro G tf high no
  obtain ⟨L,rfl,good⟩ := cert
  have neg := pack_negative ok (freq G arr)
    (fun i hi => by rw [freq,if_pos hi]; exact Int.natCast_nonneg _)
    (fun i hi => if_neg (not_lt.mpr hi))
    (by
      obtain ⟨i,hi⟩ := copies_pos G tf arr cover
      exact ⟨i.val,by simpa only [freq,if_pos i.isLt,getElem!_pos arr i.val i.isLt,
        Fin.getElem_fin] using hi⟩)
  exact (not_lt_of_ge (good G tf high no) neg)

end Six89

namespace Six89
variable {gate : ℤ → Prop}

/-- Concatenating lists of roots adds their signed coefficient vectors. -/
lemma add_verified {bits : ℕ} {a b : List (Bundle gate)} {u v : ℤ × ℕ}
    (hu : partialPack bits cj7 cj8 a = u) (hv : partialPack bits cj7 cj8 b = v) :
    partialPack bits cj7 cj8 (a ++ b) = packAdd u v := by
  rw [← pack_entries, ← hu, ← hv, ← pack_entries, ← pack_entries]
  simp only [entries,List.flatMap_append,pack_append]

end Six89
#print axioms Six89.conclude
