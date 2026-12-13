-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UDef
/-! Exact natural-number evaluation of the two sample polynomials. -/
namespace U9.Eval
open Local

def poly (k u v : ℕ) :=
  306*u*v + k*(k+1) + 9*(u*u+v*v+(2*k+1)*(131070-(u+v)))
def offset (k : ℕ) := 9*(2*k+1)*131070

def takeIn (r x y e : ℕ) :=
  if isCut r then cPay r x y e
  else Nat.mul (cWeight r) (poly (cK r) (cVal r x) (cVal r y))

def payOut (r : ℕ) :=
  if isCut r then Nat.mul 52 (cWeight r)
  else Nat.mul (cWeight r) (offset (cK r))

def cGain (r x y e : ℕ) : ℤ := (takeIn r x y e : ℤ) - payOut r

lemma cVal_small (r x : ℕ) : cVal r x < 65536 := by
  unfold cVal rawField
  change _ &&& (2^16-1) < 65536
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

lemma cGain_cut {r : ℕ} (h : isCut r = true) (x y e : ℕ) :
    cGain r x y e = cutGain r x y e := by
  simp [cGain,takeIn,payOut,h,cutGain,Nat.mul_eq]

lemma cGain_poly {r : ℕ} (h : isCut r = false) (x y e : ℕ) :
    cGain r x y e = (cWeight r : ℤ) *
      (306*(cVal r x : ℤ)*(cVal r y : ℤ) +
       9*((cVal r x : ℤ)*(cVal r x : ℤ) - (2*(cK r : ℤ)+1)*(cVal r x : ℤ) +
          ((cVal r y : ℤ)*(cVal r y : ℤ) - (2*(cK r : ℤ)+1)*(cVal r y : ℤ))) +
       (cK r : ℤ)*((cK r : ℤ)+1)) := by
  have a : cVal r x + cVal r y ≤ 131070 := by
    have := cVal_small r x
    have := cVal_small r y
    omega
  simp only [cGain,takeIn,payOut,h,Bool.false_eq_true,if_false,poly,offset,
    Nat.mul_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_sub a,Nat.cast_ofNat,Nat.cast_one]
  ring

def move7 (t i x : ℕ) := move t i (x%32) + 32*(x/32)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
lemma move_check : ∀ t < 14, ∀ i < 2, ∀ x < 32, ∀ y < 32,
    (move t i x == move t i y) = (x == y) := by decide +kernel

lemma proj_move {t i : ℕ} (ht : t < 14) (hi : i < 2) (x y : ℕ) :
    (move7 t i x % 64 == move7 t i y % 64) = (x%64 == y%64) := by
  let a := move t i (x%32)
  let b := move t i (y%32)
  have h : a = b ↔ x%32 = y%32 := by
    have q := move_check t ht i hi _ (Nat.mod_lt x (by decide)) _ (Nat.mod_lt y (by decide))
    exact ⟨fun z => beq_iff_eq.mp (q.symm.trans (beq_iff_eq.mpr z)),
      fun z => beq_iff_eq.mp (q.trans (beq_iff_eq.mpr z))⟩
  have ha : a < 32 := move_lt _ _ _
  have hb : b < 32 := move_lt _ _ _
  change ((a+32*(x/32))%64 == (b+32*(y/32))%64) = (x%64 == y%64)
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq]
  have e (r u : ℕ) (hr : r < 32) : (r+32*(u/32))%64 = r+32*(u/32%2) := by omega
  rw [e _ _ ha,e _ _ hb]
  omega

def matchRow (t i r s : ℕ) :=
  (cWeight r == cWeight s) && (isCut r == isCut s) && (cK r == cK s || isCut r) &&
  (cInside r == cInside s) && eachBelow 128 fun x => cVal r x == cVal s (move7 t i x)

lemma matchRow_eq {t i r s x y : ℕ} (ht : t < 14) (hi : i < 2)
    (hr : matchRow t i r s = true) (hx : x < 128) (hy : y < 128) (e : ℕ) :
    cGain r x y e = cGain s (move7 t i x) (move7 t i y) e := by
  simp only [matchRow,Bool.and_eq_true,eachBelow_iff,beq_iff_eq,Bool.or_eq_true] at hr
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,z⟩ := hr
  by_cases q : isCut r = true
  · rw [cGain_cut q,cGain_cut (b.symm.trans q)]
    unfold cutGain cPay cross cOutside cBit cAttach
    rw [a,d,z _ hx,z _ hy,proj_move ht hi]
  have n := c.resolve_right q
  unfold cGain takeIn payOut
  rw [if_neg q,if_neg q,b.symm,if_neg q,if_neg q,a,n,z _ hx,z _ hy]

end U9.Eval
#print axioms U9.Eval.cGain_poly
#print axioms U9.Eval.proj_move
#print axioms U9.Eval.matchRow_eq
