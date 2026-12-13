-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @lastguru-net, Left to Solve #271492. See NOTICE.
import RootsJump
open scoped BigOperators Classical
open Finset

/- Splitting extensions over admissible masks. -/
namespace SixDense
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def useMasks (js : Array ℕ) (i : ℕ) : List ℕ :=
  (List.range 64).filter fun a => valid (jumpAt 7 js i a)

def nextMask (j b : ℕ) (e : Bool) : ℕ :=
  let v (k : ℕ) := if k = 6 then e.toNat else (b / 2^k) % 2
  let w (k : ℕ) := v ((j / 2^(4*k)) % 16 % 7)
  w 0 + 2*w 1 + 4*w 2 + 8*w 3 + 16*w 4 + 32*w 5 + 64*w 6

lemma nextMask_eq (j b : ℕ) (e : Bool) :
    nextMask j b e = traceCode (fun u : Fin 7 =>
      Fin.lastCases e (fun i : Fin 6 => fastBit b i) (imageAt (n := 7) j u)) := by
  let v (k : ℕ) := if k = 6 then e.toNat else (b / 2^k) % 2
  have bit (a : ℕ) : (fastBit b a).toNat = b / 2^a % 2 := by
    unfold fastBit
    by_cases h : b / 2^a % 2 = 1 <;> simp [h]
    omega
  have hv (i : Fin 7) :
      (Fin.lastCases (motive := fun _ => Bool) e (fun i : Fin 6 => fastBit b i) i).toNat =
        v i.val := by
    refine Fin.lastCases ?_ (fun u => ?_) i
    · rfl
    · have h : u.val ≠ 6 := by omega
      simp [v,h,bit]
  have code (s : Fin 7 → Bool) : traceCode s =
      (s 0).toNat + 2*(s 1).toNat + 4*(s 2).toNat + 8*(s 3).toNat +
      16*(s 4).toNat + 32*(s 5).toNat + 64*(s 6).toNat := by
    change (((((((0*2 + (if s 6 then 1 else 0))*2 + (if s 5 then 1 else 0))*2 +
      (if s 4 then 1 else 0))*2 + (if s 3 then 1 else 0))*2 + (if s 2 then 1 else 0))*2 +
      (if s 1 then 1 else 0))*2 + (if s 0 then 1 else 0)) = _
    have hb (x : Bool) : (if x then (1:ℕ) else 0) = x.toNat := by cases x <;> rfl
    simp only [hb]
    ring
  rw [code]
  simp only [hv]
  rfl

def octType (js ks : Array ℕ) (i a b : ℕ) (e : Bool) : ℕ :=
  let j := jumpAt 7 js i a
  targetAt 8 (jumpAt 8 ks (targetAt 7 j) (nextMask j b e))

def options (a b : ℕ) : List Bool :=
  if a &&& b = 0 then [false,true] else [false]

lemma valid_overlap {a b : ℕ} (ha : a < 64) (_hb : b < 64) :
    (a &&& b = 0) ↔ ∀ i : Fin 6, ¬ (fastBit a i = true ∧ fastBit b i = true) := by
  constructor
  · intro h i
    have hh := congrArg (fun x : ℕ => x.testBit i.val) h
    change (a &&& b).testBit i = (0:ℕ).testBit i at hh
    simp [Nat.testBit_and] at hh
    simp [fastBit_eq]
    exact hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 6
    · have ht := h ⟨i,hi⟩
      simp [fastBit_eq] at ht
      simp
      grind
    · have ht : a < 2 ^ i := ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 6 ≤ i))
      simp [Nat.testBit_eq_false_of_lt ht]

end SixDense

/- Attach the contribution of each extension to its eight-vertex graph. -/
namespace SixDense
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def foldPack {α : Type} (f : α → ℤ × ℕ) : List α → ℤ × ℕ
  | [] => (0,0)
  | a :: l => packAdd (f a) (foldPack f l)

lemma pack_flatMap {α : Type} (bits : ℕ) (f : α → List (ℕ × ℤ)) (l : List α) :
    pack bits (l.flatMap f) = foldPack (fun a => pack bits (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,pack_append,ih]; rfl

def sqDigit (z a : ℕ) : ℤ := ((z / 2^(11*a) % 2048 : ℕ) : ℤ) - 1024

end SixDense

/- Two consecutive verified extensions identify a labeled pair of traces. -/
namespace SixDense
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def Jumps (n : ℕ) (ar arr js : Array ℕ) : Prop :=
  ∀ (i : Fin ar.size) (s : ℕ), s < 2 ^ n →
    let j := jumpAt (n+1) js i.val s
    (valid j = true ↔ independenceTest (colex n ar[i]) (fun u => fastBit s u) = true) ∧
    (valid j = true → (targetAt (n+1) j < arr.size ∧ injTest (imageAt (n := n+1) j) = true ∧
      checkUpper (n+1) (appendCode n ar[i] s) arr[targetAt (n+1) j]! (imageAt j) = true))

lemma independent_iff {n : ℕ} (R : Mat n) (s : Fin n → Bool) :
    independenceTest R s = true ↔ ∀ i j, s i = true → s j = true → R i j = false := by
  simp only [independenceTest, List.all_eq_true, List.mem_finRange, forall_const]
  grind

lemma pattern_legal (R : Mat 6) {a b : ℕ} (ha : a < 64) (hb : b < 64) {e : Bool}
    (h : Good (pattern R a b e)) :
    independenceTest R (fun i => fastBit a i) = true ∧
    independenceTest R (fun i => fastBit b i) = true ∧ (e = true → a &&& b = 0) := by
  have h₇ := good_on h (Fin.castSucc : Fin 7 → Fin 8)
  have he : on (pattern R a b e) Fin.castSucc = newVertex R (fun i => fastBit a i) := by
    funext i j
    simp [pattern,on]
  rw [he] at h₇
  have ho := (independent_iff _ _).mp (independence_of_good h)
  refine ⟨independence_of_good h₇,(independent_iff _ _).mpr ?_, fun ee => (valid_overlap ha hb).mpr ?_⟩
  · intro i j hi hj
    simpa using ho i.castSucc j.castSucc (by simpa using hi) (by simpa using hj)
  · intro i hi
    have hu := ho i.castSucc (Fin.last 6) (by simpa using hi.2) (by rw [Fin.lastCases_last]; exact ee)
    rw [newVertex_org_last] at hu
    exact Bool.noConfusion (hi.1.symm.trans hu)

lemma next_independent (R : Mat 6) {a b : ℕ} (ha : a < 64) (hb : b < 64) {e : Bool}
    (h : independenceTest R (fun i => fastBit b i) = true)
    (he : e = true → a &&& b = 0) :
    independenceTest (newVertex R (fun i => fastBit a i))
      (Fin.lastCases e (fun i => fastBit b i)) = true := by
  have hv := (independent_iff _ _).mp h
  have hm (i : Fin 6) (u : e = true) (v : fastBit b i = true) : fastBit a i = false := by
    have ht := (valid_overlap ha hb).mp (he u) i
    grind
  apply (independent_iff _ _).mpr
  intro i j
  refine Fin.lastCases ?_ (fun u => ?_) i <;> refine Fin.lastCases ?_ (fun w => ?_) j
  · simp only [newVertex_last_last, implies_true]
  · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, newVertex_last_org]
    exact hm _
  · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, newVertex_org_last]
    exact fun a b => hm _ b a
  · simp only [Fin.lastCases_castSucc, newVertex_org_org]
    exact hv _ _

lemma on_freezeLast {n : ℕ} (R : Mat n) (s : Fin n → Bool) (p : Equiv.Perm (Fin n)) :
    on (newVertex R s) (freezeLast p) = newVertex (on R p) (s ∘ p) := by
  funext i j
  refine Fin.lastCases ?_ (fun u => ?_) i <;> refine Fin.lastCases ?_ (fun w => ?_) j <;>
    simp [on,freezeLast]

lemma jump_apply {n : ℕ} {ar arr js : Array ℕ} (ch : Jumps n ar arr js)
    (i : Fin ar.size) (hr : ar[i] < 2^(tri n)) (s : Fin n → Bool)
    (hi : independenceTest (colex n ar[i]) s = true) :
    let j := jumpAt (n+1) js i.val (traceCode s)
    targetAt (n+1) j < arr.size ∧ Function.Injective (imageAt (n := n+1) j) ∧
      on (newVertex (colex n ar[i]) s) (imageAt j) = colex (n+1) arr[targetAt (n+1) j]! := by
  have h := ch i (traceCode s) (traceCode_lt s)
  have hp : (fun u : Fin n => fastBit (traceCode s) u) = s :=
    funext fun u => (fastBit_eq _ _).trans (traceCode_testBit s u)
  dsimp only at h
  rw [hp] at h
  obtain ⟨ht,hf,he⟩ := h.2 (h.1.mpr hi)
  have he' := checkUpper_sound he
  rw [read_append hr, hp] at he'
  exact ⟨ht, injTest_sound hf, he'⟩
lemma sixBound : ∀ i : Fin cr6.size, cr6[i] < 2^(tri 6) := by decide +kernel

lemma type_sound {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (i : Fin cr6.size) {a b : ℕ} (ha : a < 64) (hb : b < 64) (e : Bool)
    (ia : valid (jumpAt 7 js i a) = true) (ib : valid (jumpAt 7 js i b) = true)
    (he : e = true → a &&& b = 0) :
    let k := octType js ks i a b e
    k < arr.size ∧ Reindex (pattern (colex 6 cr6[i]) a b e) (colex 8 arr[k]!) := by
  let R := colex 6 cr6[i]
  let S := newVertex R (fun u => fastBit a u)
  let t : Fin 7 → Bool := Fin.lastCases e (fun i => fastBit b i)
  let j := jumpAt 7 js i a
  have hr : ∀ i : Fin cr6.size, cr6[i] < 2^(tri 6) := sixBound
  have hd := jump_apply h₇ i (hr i) _ ((h₇ i a ha).1.mp ia)
  dsimp only at hd
  rw [traceCode_fastBit (n := 6) ha] at hd
  let p := Equiv.ofBijective (imageAt (n := 7) j)
    ⟨hd.2.1,Finite.surjective_of_injective hd.2.1⟩
  let k : Fin ar.size := ⟨targetAt 7 j,hd.1⟩
  have hx : on S p = colex 7 ar[k] := hd.2.2.trans
    (congrArg (colex 7) (getElem!_pos ar _ hd.1))
  have hg : independenceTest S t = true := next_independent R ha hb ((h₇ i b hb).1.mp ib) he
  have hw : independenceTest (colex 7 ar[k]) (t ∘ p) = true := by
    rw [← hx,independent_iff]
    exact fun u v => (independent_iff _ _).mp hg (p u) (p v)
  have hd' := jump_apply h₈ k (bound k) (t ∘ p) hw
  have hs : Reindex (pattern R a b e) (newVertex (colex 7 ar[k]) (t ∘ p)) :=
    ⟨freezeLast p, (on_freezeLast S t p).trans (by rw [hx])⟩
  let l := jumpAt 8 ks k.val (traceCode (t ∘ p))
  let q := Equiv.ofBijective (imageAt (n := 8) l)
    ⟨hd'.2.1,Finite.surjective_of_injective hd'.2.1⟩
  have hty : octType js ks i a b e = targetAt 8 l := by
    unfold octType
    dsimp only
    rw [nextMask_eq]
    rfl
  dsimp only
  rw [hty]
  exact ⟨hd'.1,reindex_trans hs ⟨q,hd'.2.2⟩⟩

end SixDense

/- The sum of the weights against induced copy counts is nonnegative
under the assumption that all cuts fail. -/
namespace SixDense
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

abbrev Bundle (gate : ℤ → Prop) := Fin cr6.size × List (ℕ × Rule gate)

def evalCounts {α : Type} (f : α → ℤ) (L : List α) : ℤ := (L.map f).sum

lemma eval_flatMap {α β : Type} (f : β → ℤ) (g : α → List β) (L : List α) :
    evalCounts f (L.flatMap g) = evalCounts (fun a => evalCounts f (g a)) L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [evalCounts] at ih ⊢; exact ih

lemma eval_masks (js : Array ℕ) (i : ℕ) (f : ℕ → ℤ)
    (h : ∀ a, a < 64 → valid (jumpAt 7 js i a) ≠ true → f a = 0) :
    evalCounts f (useMasks js i) = ∑ a ∈ range 64, f a := by
  unfold evalCounts useMasks
  rw [← List.sum_toFinset f (List.nodup_range.filter _)]
  apply sum_subset
  · intro a ha
    simpa only [List.mem_toFinset,List.mem_filter,List.mem_range,mem_range] using
      (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
  · intro a ha hm
    exact h a (mem_range.mp ha) fun e =>
      hm (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp ha),e⟩))

lemma eval_masks_eq (js : Array ℕ) (i : ℕ) (f g : ℕ → ℤ)
    (eq : ∀ a, a < 64 → valid (jumpAt 7 js i a) = true → f a = g a)
    (z : ∀ a, a < 64 → valid (jumpAt 7 js i a) ≠ true → g a = 0) :
    evalCounts f (useMasks js i) = ∑ a ∈ range 64, g a := by
  rw [← eval_masks js i g z]
  apply congrArg List.sum
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨u,v⟩ := List.mem_filter.mp ha
  exact eq a (List.mem_range.mp u) v

lemma eval_options (a b : ℕ) (f g : Bool → ℤ)
    (eq : ∀ e, (e = true → a &&& b = 0) → f e = g e)
    (z : a &&& b ≠ 0 → g true = 0) :
    evalCounts f (options a b) = ∑ e, g e := by
  have hf := eq false (by simp)
  by_cases hab : a &&& b = 0
  · simp [evalCounts,options,hab,hf,eq true (fun _ => hab),add_comm]
  · simp [evalCounts,options,hab,hf,z hab]

noncomputable def freq (G : SimpleGraph (Fin 25)) (arr : Array ℕ) (k : ℕ) : ℤ :=
  if k < arr.size then copies G (colex 8 arr[k]!) else 0

lemma weighted_nonneg (G : SimpleGraph (Fin 25)) (high : gate (edges G))
    (no : ∀ c, UsesSix G c → 52 ≤ loss G c) (R : Mat 6) (rs : List (ℕ × Rule gate)) :
    0 ≤ ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      tally R a b e rs * copies G (pattern R a b e) := by
  induction rs with
  | nil => simp [tally]
  | cons q qs ih =>
    obtain ⟨w,r⟩ := q
    have st := mul_nonneg (Int.natCast_nonneg w)
      (sum_extensions G (by simp) high no R r)
    simp only [tally,add_mul,mul_assoc,sum_add_distrib]
    apply add_nonneg _ ih
    simp only [mul_sum] at st
    refine le_trans st (le_of_eq ?_)
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun e _ => ?_
    rw [quickScore_eq (mem_range.mp ha) (mem_range.mp hb)]

end SixDense

/- Expand a square of an ordered pair sum according to how many of the
two indices are repeated in the second pair. -/

namespace SixDense
variable {gate : ℤ → Prop}
open Finset

lemma double_nonneg {V : Type} [DecidableEq V] (S : Finset V) (size : S.card = 21)
    (Z : V → V → ℤ) (sym : ∀ a b, Z a b = Z b a) :
    0 ≤ ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ x ∈ (S.erase a).erase b,
      ∑ y ∈ ((S.erase a).erase b).erase x,
        Z a b * (342 * Z x y + 38 * (Z a x + Z b x) + 2 * Z a b) := by
  let F (T : Finset V) := ∑ x ∈ T, ∑ y ∈ T.erase x, Z x y
  have remove (T : Finset V) (a : V) (ha : a ∈ T) :
      F T = F (T.erase a) + 2 * ∑ x ∈ T.erase a, Z a x := by
    have split (x : V) (hx : x ∈ T.erase a) :
        (∑ y ∈ T.erase x, Z x y) = (∑ y ∈ (T.erase a).erase x, Z x y) + Z a x := by
      rw [erase_right_comm, sym a x]
      exact (sum_erase_add _ _ (mem_erase.mpr ⟨(mem_erase.mp hx).1.symm, ha⟩)).symm
    unfold F
    rw [← sum_erase_add T _ ha, sum_congr rfl split, sum_add_distrib]
    ring
  refine le_trans (show 0 ≤ F S * (342 * F S) by
    rw [← mul_assoc, mul_comm (F S) 342, mul_assoc]
    exact mul_nonneg (by decide) (mul_self_nonneg _)) (le_of_eq ?_)
  rw [show F S = ∑ a ∈ S, ∑ b ∈ S.erase a, Z a b from rfl, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b hb => ?_
  let U := (S.erase a).erase b
  have hu : U.card = 19 := by
    rw [show U = (S.erase a).erase b from rfl, card_erase_of_mem hb, card_erase_of_mem ha, size]
  simp only [← mul_sum]
  apply congrArg (Z a b * ·)
  change 342 * F S = _
  rw [remove S a ha, remove _ b hb, ← sum_erase_add _ (Z a) hb]
  simp only [sum_add_distrib, ← mul_sum]
  rw [outside_const U hu (Z a), outside_const U hu (Z b),
    outside_const U hu (fun _ => Z a b), sum_const, hu, nsmul_eq_mul, Nat.cast_ofNat]
  unfold F
  ring

end SixDense

/- A square of a rooted pair sum, including overlapping ordered pairs. -/

namespace SixDense
variable {gate : ℤ → Prop}
open scoped Classical BigOperators
open Finset

def pat4 (R : Mat 4) (a b : ℕ) (e : Bool) : Mat 6 :=
  newVertex (newVertex R (fun i => fastBit a i)) (Fin.lastCases e (fun i => fastBit b i))

def doubleScore (Z : ℕ → ℕ → Bool → ℤ) (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) : ℤ :=
  Z a b e * (342 * Z (x%16) (y%16) h + 38 * (Z a (x%16) (fastBit x 4) +
    Z b (x%16) (fastBit x 5)) + 2 * Z a b e)

lemma fourBits {a b : ℕ} (ha : a < 16) (hb : b < 16)
    (h : ∀ i : Fin 4, fastBit a i = fastBit b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 4
  · simpa only [fastBit_eq] using h ⟨i,hi⟩
  have pow : 16 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (ha.trans_le pow), Nat.testBit_lt_two_pow (hb.trans_le pow)]

lemma pat4_injective {R S : Mat 4} {a b c d : ℕ} {e f : Bool}
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16)
    (h : pat4 R a b e = pat4 S c d f) :
    R = S ∧ a = c ∧ b = d ∧ e = f := by
  have get (i j) := congrFun (congrFun h i) j
  refine ⟨?_, fourBits ha hc ?_, fourBits hb hd ?_, ?_⟩
  · funext i j
    simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc j.castSucc.castSucc
  · intro i
    simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc (Fin.last 4).castSucc
  · intro i
    simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc (Fin.last 5)
  · simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get (Fin.last 4).castSucc (Fin.last 5)

lemma sample_pat4 {V : Type} (G : SimpleGraph V) (p : Fin 4 → V) (u v : V) :
    sample G (Fin.append p ![u,v]) =
      pat4 (sample G p) (traceCode (fun i => decide (G.Adj (p i) u)))
        (traceCode (fun i => decide (G.Adj (p i) v))) (decide (G.Adj u v)) := by
  have pair : ![u,v] = (Fin.snoc (Fin.cons u Fin.elim0) v : Fin 2 → V) := by
    funext i
    fin_cases i <;> rfl
  rw [pair, Fin.append_snoc, ← Fin.snoc_eq_append, sample_snoc, sample_snoc]
  unfold pat4
  simp only [fastBit_eq, traceCode_testBit]
  congr 1
  funext i
  induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma pickPattern {m k n : ℕ} (T : Mat k → ℕ → ℕ → Bool → Mat n)
    (inj : ∀ {R S : Mat k} {a b c d : ℕ} {e f : Bool},
      a < m → b < m → c < m → d < m → T R a b e = T S c d f →
      R = S ∧ a = c ∧ b = d ∧ e = f)
    (R S : Mat k) (c d : ℕ) (f : Bool) (hc : c < m) (hd : d < m)
    (z : ℕ → ℕ → Bool → ℤ) :
    (∑ a ∈ range m, ∑ b ∈ range m, ∑ e : Bool,
      if T S c d f = T R a b e then z a b e else 0) =
      if S = R then z c d f else 0 := by
  rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
  · rw [sum_eq_single_of_mem d (mem_range.mpr hd)]
    · rw [sum_eq_single_of_mem f (mem_univ f)]
      · by_cases eq : S = R
        · subst S; simp
        · rw [if_neg eq, if_neg (fun h => eq (inj hc hd hc hd h).1)]
      · intro e _ ne
        exact if_neg (fun h => ne (inj hc hd hc hd h).2.2.2.symm)
    · intro b hb ne
      refine sum_eq_zero fun e _ => if_neg ?_
      exact fun h => ne (inj hc hd hc (mem_range.mp hb) h).2.2.1.symm
  · intro a ha ne
    refine sum_eq_zero fun b hb => sum_eq_zero fun e _ => if_neg ?_
    exact fun h => ne (inj hc hd (mem_range.mp ha) (mem_range.mp hb) h).2.1.symm

lemma octOutside (p : Fin 4 → Fin 25) (u v : Fin 25) :
    univ \ univ.image (Fin.append p ![u,v]) = ((univ \ univ.image p).erase u).erase v := by
  ext i
  simp only [mem_sdiff,mem_erase,mem_image,mem_univ,true_and,not_exists]
  rw [Fin.forall_fin_add (m := 4) (n := 2)]
  simp only [Fin.forall_fin_two, Fin.append_left, Fin.append_right,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← ne_eq, ne_comm]
  tauto

noncomputable def octTrace (G : SimpleGraph (Fin 25)) {k : ℕ} (p : Fin k → Fin 25)
    (u : Fin 25) : ℕ := traceCode (fun i => decide (G.Adj (p i) u))

lemma octTrace_pair (G : SimpleGraph (Fin 25)) (p : Fin 4 → Fin 25) (u v w : Fin 25) :
    octTrace G (Fin.append p ![u,v]) w % 16 = octTrace G p w ∧
    fastBit (octTrace G (Fin.append p ![u,v]) w) 4 = decide (G.Adj u w) ∧
    fastBit (octTrace G (Fin.append p ![u,v]) w) 5 = decide (G.Adj v w) := by
  let a := fun i => decide (G.Adj (Fin.append p ![u,v] i) w)
  let b := fun i => decide (G.Adj (p i) w)
  have last (i : Fin 2) : fastBit (traceCode a) (Fin.natAdd 4 i).val =
      decide (G.Adj (![u,v] i) w) := by
    rw [fastBit_eq, traceCode_testBit]
    simp only [a, Fin.append_right]
  refine ⟨?_, last 0, last 1⟩
  apply Nat.eq_of_testBit_eq
  intro i
  change (traceCode a % 2^4).testBit i = (traceCode b).testBit i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < 4
  · have eq := traceCode_testBit a (Fin.castAdd 2 ⟨i,hi⟩)
    simp only [a, Fin.append_left] at eq
    simp only [decide_eq_true hi, Bool.true_and]
    exact eq.trans (traceCode_testBit b ⟨i,hi⟩).symm
  · have small := (traceCode_lt b).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 4 ≤ i by omega))
    simp [hi,Nat.testBit_lt_two_pow small]

lemma double_sum (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (sym : ∀ a b e, Z a b e = Z b a e) :
    0 ≤ ∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool,
      ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
        doubleScore Z a b e x y h * copies G (pattern (pat4 R a b e) x y h) := by
  simp only [sum_copies_mul,
    sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset (Fin 8 → Fin 25)).filter Function.Injective),
    sum_comm (s := range 64) (t := (univ : Finset (Fin 8 → Fin 25)).filter Function.Injective),
    sum_comm (s := range 16) (t := (univ : Finset (Fin 8 → Fin 25)).filter Function.Injective)]
  rw [sum_append_distinct (k := 6), sum_append_distinct (k := 4)]
  refine sum_nonneg fun p hp => ?_
  let g (u v : Fin 25) := Z (octTrace G p u) (octTrace G p v) (decide (G.Adj u v))
  have gs (u v) : g u v = g v u := by
    unfold g
    rw [SimpleGraph.adj_comm, sym]
  have size : (univ \ univ.image p).card = 21 := by
    rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ (mem_filter.mp hp).2,
      card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  have cell (u v w z : Fin 25) :
      (∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool,
        ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
          if sample G (Fin.append (Fin.append p ![u,v]) ![w,z]) = pattern (pat4 R a b e) x y h
          then doubleScore Z a b e x y h else 0) =
      if sample G p = R then
        g u v * (342 * g w z + 38 * (g u w + g v w) + 2 * g u v) else 0 := by
    let q : Fin 6 → Fin 25 := Fin.append p ![u,v]
    rw [sample_pattern]
    have first (a b e) := pickPattern pattern pattern_injective (pat4 R a b e) (sample G q)
      (octTrace G q w) (octTrace G q z) (decide (G.Adj w z))
      (traceCode_lt _) (traceCode_lt _) (doubleScore Z a b e)
    simp only [octTrace, q] at first
    conv_lhs =>
      arg 2; ext a; arg 2; ext b; arg 2; ext e
      erw [first a b e]
    rw [sample_pat4]
    have second := pickPattern pat4 pat4_injective R (sample G p) (octTrace G p u)
      (octTrace G p v) (decide (G.Adj u v)) (traceCode_lt _) (traceCode_lt _)
      (fun a b e => doubleScore Z a b e (octTrace G q w) (octTrace G q z) (decide (G.Adj w z)))
    unfold octTrace q at second
    erw [second]
    obtain ⟨hw, hu, hv⟩ := octTrace_pair G p u v w
    have hz := (octTrace_pair G p u v z).1
    unfold octTrace at hw hu hv hz
    simp only [doubleScore, hw, hu, hv, hz, g, octTrace]
  simp_rw [octOutside, cell]
  by_cases eq : sample G p = R
  · simp only [if_pos eq]
    exact double_nonneg _ size g gs
  · simp [eq]

end SixDense

/- Permute the six labeled roots while keeping both outside vertices fixed. -/
namespace SixDense
variable {gate : ℤ → Prop}
open Finset

def reorder (p : Fin 6 → Fin 6) (a : ℕ) := traceCode (fun i => fastBit a (p i))

lemma reorder_bits (p : Fin 6 → Fin 6) (a : ℕ) (i : Fin 6) :
    fastBit (reorder p a) i = fastBit a (p i) :=
  (fastBit_eq _ _).trans (traceCode_testBit _ i)

lemma reorder_inv (p : Equiv.Perm (Fin 6)) {a : ℕ} (ha : a < 64) :
    reorder p.symm (reorder p a) = a := by
  rw [reorder]
  simp only [reorder_bits, Equiv.apply_symm_apply]
  exact traceCode_fastBit (n := 6) ha

lemma reorder_sum (p : Equiv.Perm (Fin 6)) (f : ℕ → ℤ) :
    ∑ a ∈ range 64, f a = ∑ a ∈ range 64, f (reorder p a) := by
  symm
  apply sum_bij' (fun a _ => reorder p a) (fun a _ => reorder p.symm a)
  · exact fun _ _ => mem_range.mpr (traceCode_lt (n := 6) _)
  · exact fun _ _ => mem_range.mpr (traceCode_lt (n := 6) _)
  · exact fun _ h => reorder_inv p (mem_range.mp h)
  · exact fun _ h => reorder_inv p.symm (mem_range.mp h)
  · exact fun _ _ => rfl

lemma pattern_on (p : Equiv.Perm (Fin 6)) (R : Mat 6) (x y : ℕ) (h : Bool) :
    on (pattern R x y h) (freezeLast (freezeLast p)) =
      pattern (on R p) (reorder p x) (reorder p y) h := by
  unfold pattern
  rw [on_freezeLast, on_freezeLast]
  simp only [reorder_bits]
  apply congrArg (newVertex _)
  funext i
  refine Fin.lastCases ?_ (fun u => ?_) i <;>
    simp only [Function.comp_apply, freezeLast, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma change_root (G : SimpleGraph (Fin 25)) (p : Equiv.Perm (Fin 6)) (R : Mat 6)
    (f : ℕ → ℕ → Bool → ℤ) :
    (∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
      f x y h * copies G (pattern (on R p) x y h)) =
    ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
      f (reorder p x) (reorder p y) h * copies G (pattern R x y h) := by
  rw [reorder_sum p]
  refine sum_congr rfl fun x _ => ?_
  rw [reorder_sum p]
  refine sum_congr rfl fun y _ => sum_congr rfl fun h _ => ?_
  rw [copies_reindex G (show Reindex (pattern R x y h) _ from
    ⟨freezeLast (freezeLast p), pattern_on p R x y h⟩)]

def shuffle (j a : ℕ) : ℕ :=
  let w (k : ℕ) := (a / 2^((j / 2^(4*k)) % 16 % 6)) % 2
  w 0 + 2*w 1 + 4*w 2 + 8*w 3 + 16*w 4 + 32*w 5

lemma reorder_fast (j a : ℕ) : reorder (imageAt (n := 6) j) a = shuffle j a := by
  have bit (b : ℕ) : (fastBit a b).toNat = a / 2^b % 2 := by
    unfold fastBit
    by_cases h : a / 2^b % 2 = 1 <;> simp [h]
    omega
  have code (s : Fin 6 → Bool) : traceCode s =
      (s 0).toNat + 2*(s 1).toNat + 4*(s 2).toNat + 8*(s 3).toNat +
      16*(s 4).toNat + 32*(s 5).toNat := by
    change ((((((0*2 + (if s 5 then 1 else 0))*2 + (if s 4 then 1 else 0))*2 +
      (if s 3 then 1 else 0))*2 + (if s 2 then 1 else 0))*2 +
      (if s 1 then 1 else 0))*2 + (if s 0 then 1 else 0)) = _
    have hb (x : Bool) : (if x then (1:ℕ) else 0) = x.toNat := by cases x <;> rfl
    simp only [hb]
    ring
  simp only [reorder, code, bit]
  rfl

end SixDense

/- Exchange the two vertices added to a four-vertex root. This lets us
evaluate one contribution for each unordered pair of traces. -/
namespace SixDense
variable {gate : ℤ → Prop}
open Finset

def orient (a b : ℕ) : ℤ := if a < b then 2 else if a = b then 1 else 0

lemma orient_sum (S : Finset ℕ) (L : ℕ → ℕ → ℤ) (sym : ∀ a b, L a b = L b a) :
    (∑ a ∈ S, ∑ b ∈ S, orient a b * L a b) = ∑ a ∈ S, ∑ b ∈ S, L a b := by
  have pair (a b : ℕ) :
      orient a b * L a b + orient b a * L b a = 2 * L a b := by
    rw [sym b a, ← add_mul]
    have h : orient a b + orient b a = 2 := by unfold orient; split_ifs <;> omega
    rw [h]
  have h := sum_congr (s₁ := S) rfl (fun a _ => sum_congr (s₁ := S) rfl (fun b _ => pair a b))
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [sum_comm (f := fun a b => orient b a * L b a)] at h
  omega

def swap45 : Equiv.Perm (Fin 6) := Equiv.swap 4 5

lemma swap45_pat4 (R : Mat 4) (a b : ℕ) (e : Bool) :
    on (pat4 R a b e) swap45 = pat4 R b a e := by
  have fix (k : Fin 4) : swap45 k.castSucc.castSucc = k.castSucc.castSucc := by
    fin_cases k <;> rfl
  have x : swap45 (Fin.last 5) = (Fin.last 4).castSucc := rfl
  have y : swap45 (Fin.last 4).castSucc = Fin.last 5 := rfl
  funext i j
  refine Fin.lastCases ?_ (fun u => Fin.lastCases ?_ (fun i => ?_) u) i <;>
    refine Fin.lastCases ?_ (fun v => Fin.lastCases ?_ (fun j => ?_) v) j <;>
    simp only [on, x, y, fix, pat4, newVertex_org_org, newVertex_org_last,
      newVertex_last_org, newVertex_last_last, Fin.lastCases_castSucc, Fin.lastCases_last]

lemma swap45_low (x : ℕ) : reorder swap45 x % 16 = x % 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (reorder swap45 x % 2^4).testBit i = (x % 2^4).testBit i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 4
  · have fix (k : Fin 4) : swap45 k.castSucc.castSucc = k.castSucc.castSucc := by
      fin_cases k <;> rfl
    have eq := reorder_bits swap45 x (⟨i,hi⟩ : Fin 4).castSucc.castSucc
    rw [fix, fastBit_eq, fastBit_eq] at eq
    exact congrArg (fun z => decide (i < 4) && z) eq
  · simp [hi]

lemma double_swap (Z : ℕ → ℕ → Bool → ℤ) (sym : ∀ a b e, Z a b e = Z b a e)
    (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) :
    doubleScore Z a b e (reorder swap45 x) (reorder swap45 y) h =
    doubleScore Z b a e x y h := by
  have s4 : fastBit (reorder swap45 x) 4 = fastBit x 5 := reorder_bits swap45 x 4
  have s5 : fastBit (reorder swap45 x) 5 = fastBit x 4 := reorder_bits swap45 x 5
  unfold doubleScore
  rw [swap45_low, swap45_low, s4, s5, sym a b e, add_comm (Z a (x % 16) _)]

lemma double_half (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (sym : ∀ a b e, Z a b e = Z b a e) :
    0 ≤ ∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool,
      ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
        (orient a b * doubleScore Z a b e x y h) * copies G (pattern (pat4 R a b e) x y h) := by
  let L (a b : ℕ) := ∑ e : Bool, ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
    doubleScore Z a b e x y h * copies G (pattern (pat4 R a b e) x y h)
  have flip (a b : ℕ) : L a b = L b a := by
    refine sum_congr rfl fun e _ => ?_
    have eq := change_root G swap45 (pat4 R b a e) (doubleScore Z a b e)
    simp only [swap45_pat4, double_swap Z sym] at eq
    exact eq
  simp only [mul_assoc, ← mul_sum]
  rw [orient_sum (range 16) L flip]
  exact double_sum G R Z sym

end SixDense

#print axioms SixDense.double_sum
