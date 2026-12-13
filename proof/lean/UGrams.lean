-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UCovers9
/- ## Validity of the packed vectors -/
namespace U9
open Local
set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
lemma vectorsOK : ∀ i < 1285, (fun i => good (vec i)) i = true :=
  part.all (part.join (b:=640) (part.join (b:=320) (part.join (b:=160) (part.join (b:=64) (part.join (b:=32) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=96) (by decide +kernel)
    (part.join (b:=128) (by decide +kernel)
    (by decide +kernel))))
    (part.join (b:=224) (part.join (b:=192) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=256) (by decide +kernel)
    (part.join (b:=288) (by decide +kernel)
    (by decide +kernel)))))
    (part.join (b:=480) (part.join (b:=384) (part.join (b:=352) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=416) (by decide +kernel)
    (part.join (b:=448) (by decide +kernel)
    (by decide +kernel))))
    (part.join (b:=544) (part.join (b:=512) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=576) (by decide +kernel)
    (part.join (b:=608) (by decide +kernel)
    (by decide +kernel))))))
    (part.join (b:=960) (part.join (b:=800) (part.join (b:=704) (part.join (b:=672) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=736) (by decide +kernel)
    (part.join (b:=768) (by decide +kernel)
    (by decide +kernel))))
    (part.join (b:=864) (part.join (b:=832) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=896) (by decide +kernel)
    (part.join (b:=928) (by decide +kernel)
    (by decide +kernel)))))
    (part.join (b:=1120) (part.join (b:=1024) (part.join (b:=992) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=1056) (by decide +kernel)
    (part.join (b:=1088) (by decide +kernel)
    (by decide +kernel))))
    (part.join (b:=1216) (part.join (b:=1152) (by decide +kernel)
    (part.join (b:=1184) (by decide +kernel)
    (by decide +kernel)))
    (part.join (b:=1248) (by decide +kernel)
    (part.join (b:=1280) (by decide +kernel)
    (by decide +kernel)))))))
lemma vec_ok {i : ℕ} (hi : i < nVal) : good (vec i) = true := vectorsOK _ hi
end U9

/- ## Matrix forms on the exterior pairs and triples -/
namespace U9.Eval
open Local

def totalN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | i+1, f => Nat.add (totalN i f) (f i)

def quadratic (w n : ℕ) (f : ℕ → ℕ) :=
  totalN n fun i => totalN n fun j =>
    Nat.mul (rawField w 36 68719476735 (Nat.add (Nat.mul n i) j)) (product (f i) (f j))

def bit3 (a b c : Bool) := a.toNat + 2*b.toNat + 4*c.toNat

def probe3 (g : Adj) (t a b c : ℕ) :=
  vec (f3 t (neighbors g 3 a) (neighbors g 3 b) (neighbors g 3 c)
    (bit3 (g a b) (g a c) (g b c)))

def probe5 (g : Adj) (t a b : ℕ) :=
  vec (f5 t (neighbors g 5 a) (neighbors g 5 b) (g a b).toNat)
def ind30 : ℕ := 0x65554444443333333333
def ind31 : ℕ := 0x77667665557665554444
def ind32 : ℕ := 0x88878878768878768765
def wt3 : ℕ := 0x1aa5b8000a8c438000a8c438000a8c438000a8c438000a8c438000a8c438005eee5f8005eee5f8005eee5f8000a8c438000a8c438000a8c438005eee5f8005eee5f8005eee5f8005eee5f8005eee5f8005eee5f8064dd4578000a8c4380001aa5b8000a8c438000a8c438000a8c438005eee5f8005eee5f8000a8c438000a8c438005eee5f8000a8c438005eee5f8005eee5f8000a8c438000a8c438005eee5f8005eee5f8005eee5f8064dd4578005eee5f8000a8c438000a8c4380001aa5b8000a8c438005eee5f8000a8c438005eee5f8000a8c438005eee5f8000a8c438005eee5f8000a8c438005eee5f8000a8c438005eee5f8000a8c438005eee5f8064dd4578005eee5f8005eee5f8000a8c438000a8c438000a8c4380001aa5b8005eee5f8005eee5f8000a8c438005eee5f8000a8c438000a8c438005eee5f8005eee5f8000a8c438005eee5f8000a8c438000a8c438064dd4578005eee5f8005eee5f8005eee5f8000a8c438000a8c438005eee5f8005eee5f80001aa5b8000a8c438000a8c438000a8c438000a8c438005eee5f8000a8c438005eee5f8005eee5f8005eee5f8005eee5f8064dd4578000a8c438000a8c438005eee5f8005eee5f8000a8c438005eee5f8000a8c438005eee5f8000a8c4380001aa5b8000a8c438000a8c438005eee5f8000a8c438005eee5f8000a8c438005eee5f8005eee5f8064dd4578005eee5f8000a8c438005eee5f8000a8c438005eee5f8000a8c438005eee5f8005eee5f8000a8c438000a8c438000a8c4380001aa5b8005eee5f8000a8c438000a8c438005eee5f8005eee5f8000a8c438064dd4578005eee5f8005eee5f8005eee5f8000a8c438000a8c438005eee5f8005eee5f8000a8c438000a8c438005eee5f8000a8c438000a8c438005eee5f80001aa5b8000a8c438000a8c438005eee5f8005eee5f8064dd4578000a8c438005eee5f8005eee5f8000a8c438005eee5f8005eee5f8000a8c438005eee5f8000a8c438005eee5f8000a8c438000a8c438005eee5f8000a8c438000a8c4380001aa5b8000a8c438005eee5f8064dd4578005eee5f8005eee5f8000a8c438005eee5f8005eee5f8000a8c438005eee5f8000a8c438005eee5f8005eee5f8000a8c438000a8c438005eee5f8000a8c438000a8c438000a8c438000a8c4380001aa5b8064dd4578005eee5f8005eee5f8005eee5f8005eee5f8000a8c438005eee5f8005eee5f8000a8c438000a8c438000a8c438000a8c438005eee5f8005eee5f8000a8c438005eee5f8005eee5f8005eee5f8005eee5f8064dd45780001aa5b8000a8c438000a8c438000a8c438000a8c438005eee5f8000a8c438000a8c438005eee5f8005eee5f8000a8c438005eee5f8000a8c438005eee5f8005eee5f8000a8c438005eee5f8005eee5f8064dd4578005eee5f8000a8c4380001aa5b8000a8c438000a8c438005eee5f8000a8c438000a8c438005eee5f8000a8c438005eee5f8000a8c438005eee5f8005eee5f8000a8c438005eee5f8005eee5f8000a8c438064dd4578005eee5f8005eee5f8000a8c438000a8c4380001aa5b8005eee5f8000a8c438000a8c438005eee5f8000a8c438000a8c438005eee5f8005eee5f8000a8c438000a8c438005eee5f8005eee5f8005eee5f8064dd4578000a8c438005eee5f8005eee5f8000a8c438000a8c438005eee5f80001aa5b8000a8c438000a8c438000a8c438005eee5f8005eee5f8000a8c438005eee5f8000a8c438005eee5f8000a8c438005eee5f8064dd4578005eee5f8005eee5f8000a8c438005eee5f8000a8c438005eee5f8000a8c438000a8c4380001aa5b8000a8c438005eee5f8000a8c438005eee5f8000a8c438005eee5f8005eee5f8000a8c438000a8c438064dd4578005eee5f8005eee5f8005eee5f8005eee5f8000a8c438005eee5f8000a8c438000a8c438000a8c438000a8c4380001aa5b8005eee5f8005eee5f8000a8c438000a8c438005eee5f8005eee5f8005eee5f8064dd4578000a8c438000a8c438005eee5f8000a8c438005eee5f8005eee5f8000a8c438000a8c438005eee5f8000a8c438005eee5f8005eee5f80001aa5b8000a8c438000a8c438000a8c438005eee5f8005eee5f8064dd4578005eee5f8000a8c438005eee5f8000a8c438005eee5f8000a8c438005eee5f8000a8c438005eee5f8000a8c438005eee5f8000a8c438005eee5f8000a8c4380001aa5b8000a8c438000a8c438005eee5f8064dd4578005eee5f8005eee5f8005eee5f8000a8c438000a8c438005eee5f8005eee5f8000a8c438005eee5f8000a8c438000a8c438005eee5f8005eee5f8000a8c438000a8c438000a8c4380001aa5b8000a8c438064dd4578005eee5f8005eee5f8005eee5f8005eee5f8005eee5f8005eee5f8000a8c438000a8c438000a8c438005eee5f8005eee5f8005eee5f8000a8c438000a8c438000a8c438000a8c438000a8c438000a8c4380001aa5b80
def balance3 : ℕ := 0x1a9cc454300000000000000000
def obs3 (g : Adj) (t i : ℕ) := probe3 g t (permAt ind30 i) (permAt ind31 i) (permAt ind32 i)
def raw3 (g : Adj) := quadratic wt3 20 (obs3 g (tag 3 (root g 3)))
def score3 (g : Adj) : ℤ := (balance3 : ℤ) - raw3 g
def ind50 : ℕ := 0x766555
def ind51 : ℕ := 0x887876
def wt5 : ℕ := 0xaf57800062a13800062a13800062a13800062a1380068cb4b800062a1380000af57800062a13800062a1380068cb4b800062a13800062a13800062a1380000af5780068cb4b800062a13800062a13800062a13800062a1380068cb4b80000af57800062a13800062a13800062a1380068cb4b800062a13800062a1380000af57800062a1380068cb4b800062a13800062a13800062a13800062a1380000af5780
def balance5 : ℕ := 0x67b3d80c0000000000000000
def obs5 (g : Adj) (t i : ℕ) := probe5 g t (permAt ind50 i) (permAt ind51 i)
def raw5 (g : Adj) := quadratic wt5 6 (obs5 g (tag 5 (root g 5)))
def score5 (g : Adj) : ℤ := (balance5 : ℤ) - raw5 g
end U9.Eval

/- ## Exterior subsets and their intersection weights -/
namespace U9.Eval
open Finset Local

lemma totalN_eq (n : ℕ) (f : ℕ → ℕ) : totalN n f = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [totalN]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

def weight (w n i j : ℕ) := rawField w 36 68719476735 (Nat.add (Nat.mul n i) j)

def quadraticConst (w n : ℕ) :=
  totalN n fun i => totalN n fun j => weight w n i j * 2449958197289549824

lemma quad_eq {w n B : ℕ} (hb : quadraticConst w n = B)
    (f : ℕ → ℕ) :
    (B : ℤ) - quadratic w n f =
      ∑ i : Fin n, ∑ j : Fin n, (weight w n i.val j.val : ℤ) * gram (f i.val) (f j.val) := by
  rw [← hb, quadraticConst, quadratic]
  simp only [gram, mul_sub, sum_sub_distrib, totalN_eq, Nat.cast_sum, weight,
    Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]
def ix30 (i : Fin 20) := Fin.ofNat 9 (permAt ind30 i.val)
def ix31 (i : Fin 20) := Fin.ofNat 9 (permAt ind31 i.val)
def ix32 (i : Fin 20) := Fin.ofNat 9 (permAt ind32 i.val)

def ext3 : Fin 20 ↪ Finset (Fin 9) where
  toFun i := {ix30 i, ix31 i, ix32 i}
  inj' := by
    change ∀ ⦃i j : Fin 20⦄, ({ix30 i, ix31 i, ix32 i} : Finset (Fin 9)) = {ix30 j, ix31 j, ix32 j} → i = j
    decide +kernel

lemma ext3_index :
    (univ \ univ.filter (fun j : Fin 9 => j.val < 3)).powersetCard 3 =
      univ.map ext3 := by decide +kernel

lemma ext3_card (i : Fin 20) : (ext3 i).card = 3 := by
  revert i
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma ext3_weight (i j : Fin 20) :
    sampleWeight 9 3 (ext3 i ∪ ext3 j).card = weight wt3 20 i.val j.val := by
  revert i j
  decide +kernel

lemma balance3_eq : quadraticConst wt3 20 = balance3 := by decide +kernel

lemma obs3_index (g : Adj) (h : ℕ) (i : Fin 20) :
    obs3 g h i.val = probe3 g h (ix30 i).val (ix31 i).val (ix32 i).val := by
  fin_cases i <;> rfl

lemma score3_eq (g : Adj) : score3 g =
    ∑ i : Fin 20, ∑ j : Fin 20, (sampleWeight 9 3 (ext3 i ∪ ext3 j).card : ℤ) *
      gram (obs3 g (tag 3 (root g 3)) i.val) (obs3 g (tag 3 (root g 3)) j.val) := by
  simp only [ext3_weight, score3, raw3, quad_eq balance3_eq]

def ix50 (i : Fin 6) := Fin.ofNat 9 (permAt ind50 i.val)
def ix51 (i : Fin 6) := Fin.ofNat 9 (permAt ind51 i.val)

def ext5 : Fin 6 ↪ Finset (Fin 9) where
  toFun i := {ix50 i, ix51 i}
  inj' := by
    change ∀ ⦃i j : Fin 6⦄, ({ix50 i, ix51 i} : Finset (Fin 9)) = {ix50 j, ix51 j} → i = j
    decide +kernel

lemma ext5_index :
    (univ \ univ.filter (fun j : Fin 9 => j.val < 5)).powersetCard 2 =
      univ.map ext5 := by decide +kernel

lemma ext5_card (i : Fin 6) : (ext5 i).card = 2 := by
  revert i
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma ext5_weight (i j : Fin 6) :
    sampleWeight 9 5 (ext5 i ∪ ext5 j).card = weight wt5 6 i.val j.val := by
  revert i j
  decide +kernel

lemma balance5_eq : quadraticConst wt5 6 = balance5 := by decide +kernel

lemma obs5_index (g : Adj) (h : ℕ) (i : Fin 6) :
    obs5 g h i.val = probe5 g h (ix50 i).val (ix51 i).val := by
  fin_cases i <;> rfl

lemma score5_eq (g : Adj) : score5 g =
    ∑ i : Fin 6, ∑ j : Fin 6, (sampleWeight 9 5 (ext5 i ∪ ext5 j).card : ℤ) *
      gram (obs5 g (tag 5 (root g 5)) i.val) (obs5 g (tag 5 (root g 5)) j.val) := by
  simp only [ext5_weight, score5, raw5, quad_eq balance5_eq]

end U9.Eval

/- ## Equivariance of the tables under relabeling the roots -/
namespace U9.Eval
open Local

def auto {k : ℕ} (h : ℕ) (p : Equiv.Perm (Fin k)) : Prop :=
  ∀ i j : Fin k, edgeBit h (p i).val (p j).val = edgeBit h i.val j.val

def act3 (a b c x : ℕ) :=
  0 + (if x.testBit a then 1 else 0) +
    (if x.testBit b then 2 else 0) +
    (if x.testBit c then 4 else 0)

def goodPerm3 (h a b c : ℕ) : Bool :=
  a != b &&
  a != c &&
  b != c &&
  (edgeBit h a b == edgeBit h 0 1) &&
  (edgeBit h a c == edgeBit h 0 2) &&
  (edgeBit h b c == edgeBit h 1 2)

def verify3 (h : ℕ) (f : (ℕ → ℕ) → Bool) : Bool :=
  eachBelow 3 fun a => eachBelow 3 fun b => eachBelow 3 fun c =>
    !goodPerm3 h a b c || f (act3 a b c)

lemma verify3_sound {h : ℕ} {f : (ℕ → ℕ) → Bool} (hf : verify3 h f = true)
    {p : Equiv.Perm (Fin 3)} (hp : auto h p) : f (permV p) = true := by
  have ne (i j : Fin 3) (hh : i ≠ j) : (p i).val ≠ (p j).val :=
    fun he => hh (p.injective (Fin.ext he))
  have hg : goodPerm3 h (p 0).val (p 1).val (p 2).val = true := by
    simp only [goodPerm3, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨ne 0 1 (by decide), ne 0 2 (by decide)⟩, ne 1 2 (by decide)⟩, hp 0 1⟩, hp 0 2⟩, hp 1 2⟩
  simp only [verify3, eachBelow_iff] at hf
  have hi := hf _ (p 0).isLt _ (p 1).isLt _ (p 2).isLt
  rw [hg, Bool.not_true, Bool.false_or] at hi
  exact hi

def act5 (a b c d e x : ℕ) :=
  0 + (if x.testBit a then 1 else 0) +
    (if x.testBit b then 2 else 0) +
    (if x.testBit c then 4 else 0) +
    (if x.testBit d then 8 else 0) +
    (if x.testBit e then 16 else 0)

def goodPerm5 (h a b c d e : ℕ) : Bool :=
  a != b &&
  a != c &&
  a != d &&
  a != e &&
  b != c &&
  b != d &&
  b != e &&
  c != d &&
  c != e &&
  d != e &&
  (edgeBit h a b == edgeBit h 0 1) &&
  (edgeBit h a c == edgeBit h 0 2) &&
  (edgeBit h a d == edgeBit h 0 3) &&
  (edgeBit h a e == edgeBit h 0 4) &&
  (edgeBit h b c == edgeBit h 1 2) &&
  (edgeBit h b d == edgeBit h 1 3) &&
  (edgeBit h b e == edgeBit h 1 4) &&
  (edgeBit h c d == edgeBit h 2 3) &&
  (edgeBit h c e == edgeBit h 2 4) &&
  (edgeBit h d e == edgeBit h 3 4)

def verify5 (h : ℕ) (f : (ℕ → ℕ) → Bool) : Bool :=
  eachBelow 5 fun a => eachBelow 5 fun b => eachBelow 5 fun c => eachBelow 5 fun d => eachBelow 5 fun e =>
    !goodPerm5 h a b c d e || f (act5 a b c d e)

lemma verify5_sound {h : ℕ} {f : (ℕ → ℕ) → Bool} (hf : verify5 h f = true)
    {p : Equiv.Perm (Fin 5)} (hp : auto h p) : f (permV p) = true := by
  have ne (i j : Fin 5) (hh : i ≠ j) : (p i).val ≠ (p j).val :=
    fun he => hh (p.injective (Fin.ext he))
  have hg : goodPerm5 h (p 0).val (p 1).val (p 2).val (p 3).val (p 4).val = true := by
    simp only [goodPerm5, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ne 0 1 (by decide), ne 0 2 (by decide)⟩, ne 0 3 (by decide)⟩, ne 0 4 (by decide)⟩, ne 1 2 (by decide)⟩, ne 1 3 (by decide)⟩, ne 1 4 (by decide)⟩, ne 2 3 (by decide)⟩, ne 2 4 (by decide)⟩, ne 3 4 (by decide)⟩, hp 0 1⟩, hp 0 2⟩, hp 0 3⟩, hp 0 4⟩, hp 1 2⟩, hp 1 3⟩, hp 1 4⟩, hp 2 3⟩, hp 2 4⟩, hp 3 4⟩
  simp only [verify5, eachBelow_iff] at hf
  have hi := hf _ (p 0).isLt _ (p 1).isLt _ (p 2).isLt _ (p 3).isLt _ (p 4).isLt
  rw [hg, Bool.not_true, Bool.false_or] at hi
  exact hi

def inv3 (t : ℕ) (p : ℕ → ℕ) : Bool :=
  eachBelow 8 fun a => eachBelow 8 fun b => eachBelow 8 fun c => eachBelow 8 fun e =>
    f3 t a b c e == f3 t (p a) (p b) (p c) e

def inv5 (t : ℕ) (p : ℕ → ℕ) : Bool :=
  eachBelow 32 fun a => eachBelow 32 fun b => eachBelow 2 fun e =>
    f5 t a b e == f5 t (p a) (p b) e

def swap3 (t : ℕ) : Bool :=
  eachBelow 8 fun a => eachBelow 8 fun b => eachBelow 8 fun c =>
  eachBelow 2 fun x => eachBelow 2 fun y => eachBelow 2 fun z =>
    let v := f3 t a b c (x+2*y+4*z)
    decide (v < nVal) && (v == f3 t b a c (x+2*z+4*y)) && (v == f3 t a c b (y+2*x+4*z))

def swap5 (t : ℕ) : Bool :=
  eachBelow 32 fun a => eachBelow 32 fun b => eachBelow 2 fun e =>
    decide (f5 t a b e < nVal) && (f5 t a b e == f5 t b a e)

end U9.Eval

/- ## Generating root actions from two permutations -/
namespace U9.Eval
open Local
/- For each root type, two maps on neighborhoods suffice. The path for each
automorphism is a word in these maps. genCheck verifies the resulting action
on all 32 possible neighborhoods, independently of the path lookup method. -/
def moves : ℕ := 0xff9eebd8e6de96a9c862ef1acad0a4ce1288c020fbfceeb78cdaf4aca708b9ec6a968498e4288600ffb7aef338bda72ad2307b96a6b1283986229020fefdaee7987adca6a588bced2ac69038cc228480ffbbcdeb38bdab49ca307b9ac5a928398a418820ff7dcde758bd6d49c6507b5cc5a548394c418440ffbbcdeb38bdab49ca307b9ac5a928398a418820ffb7aef3387b96a6b128bda72ad2303986229020ffbbcdeb387b9ac5a928bdab49ca30398a418820fbee7dae63f3ac6d2a42eb6a5ca621e3284c2200ffbbcdeb38bdab49ca307b9ac5a928398a418820ffb7aef338bda72ad2307b96a6b1283986229020fdfb5dcf31f5b94d4b1079da558d217198450900ffb7aef338bda72ad2307b96a6b1283986229020ffbbcdeb38bdab49ca307b9ac5a928398a418820fbee7dae63eb6a5ca621f3ac6d2a42e3284c2200ff9eede96abd8e69c862ef1acce128ad0a48c020fbfcedaf4aeb78cca708b9ec698e42a968488600fefdabced2ee798ac6907adca38cc26a58828480fdfd6ed794dcf52cc71079dc66958458d4248500ffb7aef338bda72ad2307b96a6b1283986229020fefdaee798bced2ac6907adca6a58838cc228480ff7dcde758bd6d49c6507b5cc5a548394c418440ffbbcbdab4deb389ca307b9ac398a45a92818820ffbbcbdab4deb389ca307b9ac398a45a92818820fbee7eb6a5dae63ca621f3ac6e3284d2a42c2200fbfceeb78cdaf4aca708b9ec6a968498e4288600ff9eeef1acde96ace128bd8e6ad0a49c8628c020
def wordData : ℕ := 0xc0040000000000000200b000030000001407010020000000000000000000003c00010000001702c050300201c0800c010000000400000000000100000000000000000000000050040302c000000001c040080000000000010000000405000020000100000000000000000803000050000100007000040000002c000001700000000000180a0002d0740000000000000000b00000000040000000000000000040d000000000002400000000000001400000070000000000000020001600000000000440000c0004c00020000001b0000000000040000840003800000000000000000000000000000027000000000000000010000000301400000020000100000000000000101400008000000f00002014000000301000000000040005c0000000030080000001c0b000002540000000000000c4000000000000000000000000000000000000000000000001d00000000000000000000000000000440000000000000000000000000000000000000008000000000000000b30dc0000000000000000000000000000006b00000224000000000000000340000000000000000000000000000000000000000164000000000000000001a8000000000000000000000000000000000000005c000000002c00000f10000000000000000000000000058000001400000000000ac00000750000045c000000000000000000000000000000000400019800000000cc0000000000000000a0006300000000000000036000000000000000000000000000005400000000000000000000000000000000000000a8000000000000000000000000000000000003a000000000000000000000000000000000000002224c0000000000000006c0000000000000000e40000000000000000000000000000000000000078070001c2c40011c000000300000230000007100000000000000000000000090000000000000a7000000000000000000060002600077000000000000013000000000000000000000000000000074460009800023000000000000000000000000000000000000000000000000000006400027000a80200025c00004a4000730000000000000000000000000000000000000000000000000000000000000000000000120000000000000000580004a0000000000000001e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00000068e3000000d800000000001865c000000000000000000000000000000000000000000000910000000000010350000015c00000000000000000000000b0000000000000000000000000000000000643c00054000000000e00043000000000c000d700000000000000000000000000000000000000003900514c000004b3cc00000000002934c670000000000000000000000000000450000000000000000000000000354ca0000000000084000000000000000001540000028000000000000000000000ec0000000000000e000000000000000000000000000000000000000000000000000000000000000000000000022c0d0004900000000e7000003440000000000cb094001a400000000000000000000000000000078000000000000000000680000000000000000000000000000000000000024000000000000000000c90004400000000e8000000000000000000000008a000001940000000000a300000000000004c0000014400000000c8120000000000000003300000000000000000000000000000000000000
def offsets : ℕ := 0x3f003df03dd03d603c303c003ba03b803a503460339033303190000
def moduli : ℕ := 0x1700110002000700130003000600020013005f000d0006001a0319

def move (t i x : ℕ) := rawField moves 5 31 (64*t+32*i+x)
def pathWord (t : ℕ) (p : ℕ → ℕ) : ℕ :=
  let h := p 1 + 32 * (p 2 + 32 * (p 4 + 32 * p 8))
  rawField wordData 10 1023 (rawField offsets 16 65535 t + h % rawField moduli 16 65535 t)

def walk (t : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | n+1, w, x => if w = 0 then x else walk t n ((w-1)/2) (move t ((w-1)%2) x)

def genCheck (t : ℕ) : Bool :=
  verify5 (rootOf 5 t) fun p => eachBelow 32 fun x =>
    p x == walk t 10 (pathWord t p) x

lemma move_lt (t i x : ℕ) : move t i x < 32 := by
  unfold move rawField
  change _ &&& (2^5-1) < 32
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

lemma walk_lt (t n w x : ℕ) (hx : x < 32) : walk t n w x < 32 := by
  induction n generalizing w x with
  | zero => exact hx
  | succ n ih =>
    rw [walk]
    split
    · exact hx
    exact ih _ _ (move_lt _ _ _)

end U9.Eval

/- ## Checking root actions -/
namespace U9.Eval
open Local
set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma sw3OK : ∀ i < 3, (swap3) i = true :=
  part.all (part.join (b:=1) (by decide +kernel)
    (part.join (b:=2) (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma in3OK : ∀ i < 3, (fun t => verify3 (rootOf 3 t) (inv3 t)) i = true :=
  part.all (part.join (b:=1) (by decide +kernel)
    (part.join (b:=2) (by decide +kernel)
    (by decide +kernel)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma sw5OK : ∀ i < 14, (swap5) i = true :=
  part.all (part.join (b:=7) (part.join (b:=3) (part.join (b:=1) (by decide +kernel)
    (part.join (b:=2) (by decide +kernel)
    (by decide +kernel)))
    (part.join (b:=5) (part.join (b:=4) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=6) (by decide +kernel)
    (by decide +kernel))))
    (part.join (b:=10) (part.join (b:=8) (by decide +kernel)
    (part.join (b:=9) (by decide +kernel)
    (by decide +kernel)))
    (part.join (b:=12) (part.join (b:=11) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=13) (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma genOK : ∀ i < 14, (genCheck) i = true :=
  part.all (part.join (b:=7) (part.join (b:=3) (part.join (b:=1) (by decide +kernel)
    (part.join (b:=2) (by decide +kernel)
    (by decide +kernel)))
    (part.join (b:=5) (part.join (b:=4) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=6) (by decide +kernel)
    (by decide +kernel))))
    (part.join (b:=10) (part.join (b:=8) (by decide +kernel)
    (part.join (b:=9) (by decide +kernel)
    (by decide +kernel)))
    (part.join (b:=12) (part.join (b:=11) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=13) (by decide +kernel)
    (by decide +kernel)))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma ixOK : ∀ i < 28, (fun i => inv5 (i/2) (move (i/2) (i%2))) i = true :=
  part.all (part.join (b:=14) (part.join (b:=7) (part.join (b:=3) (part.join (b:=1) (by decide +kernel)
    (part.join (b:=2) (by decide +kernel)
    (by decide +kernel)))
    (part.join (b:=5) (part.join (b:=4) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=6) (by decide +kernel)
    (by decide +kernel))))
    (part.join (b:=10) (part.join (b:=8) (by decide +kernel)
    (part.join (b:=9) (by decide +kernel)
    (by decide +kernel)))
    (part.join (b:=12) (part.join (b:=11) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=13) (by decide +kernel)
    (by decide +kernel)))))
    (part.join (b:=21) (part.join (b:=17) (part.join (b:=15) (by decide +kernel)
    (part.join (b:=16) (by decide +kernel)
    (by decide +kernel)))
    (part.join (b:=19) (part.join (b:=18) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=20) (by decide +kernel)
    (by decide +kernel))))
    (part.join (b:=24) (part.join (b:=22) (by decide +kernel)
    (part.join (b:=23) (by decide +kernel)
    (by decide +kernel)))
    (part.join (b:=26) (part.join (b:=25) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=27) (by decide +kernel)
    (by decide +kernel))))))

end U9.Eval

/- ## A table entry is intrinsic to the rooted graph and the exterior set -/
namespace U9.Eval
open Local SimpleGraph Finset

lemma bit_lt (b : Bool) : b.toNat < 2 := by cases b <;> decide

lemma bit3_lt (a b c : Bool) : bit3 a b c < 8 := by
  have := bit_lt a
  have := bit_lt b
  have := bit_lt c
  unfold bit3
  omega

lemma sw3 {t a b c : ℕ} (ht : t < 3) (ha : a < 8) (hb : b < 8) (hc : c < 8)
    (x y z : Bool) :
    (f3 t a b c (bit3 x y z) < nVal ∧
      f3 t a b c (bit3 x y z) = f3 t b a c (bit3 x z y)) ∧
      f3 t a b c (bit3 x y z) = f3 t a c b (bit3 y x z) := by
  have h := sw3OK _ ht
  simp only [swap3, eachBelow_iff, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h _ ha _ hb _ hc _ (bit_lt x) _ (bit_lt y) _ (bit_lt z)

lemma sw5 {t a b : ℕ} (ht : t < 14) (ha : a < 32) (hb : b < 32) (x : Bool) :
    f5 t a b x.toNat < nVal ∧ f5 t a b x.toNat = f5 t b a x.toNat := by
  have h := sw5OK _ ht
  simp only [swap5, eachBelow_iff, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h _ ha _ hb _ (bit_lt x)

lemma perm3 {t a b c e : ℕ} (ht : t < 3) {p : Equiv.Perm (Fin 3)}
    (hp : auto (rootOf 3 t) p) (ha : a < 8) (hb : b < 8) (hc : c < 8) (he : e < 8) :
    f3 t a b c e = f3 t (permV p a) (permV p b) (permV p c) e := by
  have h := verify3_sound (in3OK t ht) hp
  simp only [inv3, eachBelow_iff, beq_iff_eq] at h
  exact h _ ha _ hb _ hc _ he

lemma path_perm {t : ℕ} (ht : t < 14) {p : Equiv.Perm (Fin 5)}
    (hp : auto (rootOf 5 t) p) {x : ℕ} (hx : x < 32) :
    permV p x = walk t 10 (pathWord t (permV p)) x := by
  have h := verify5_sound (genOK t ht) hp
  exact beq_iff_eq.mp ((eachBelow_iff _ _).mp h x hx)

lemma move_inv {t i : ℕ} (ht : t < 14) (hi : i < 2) : inv5 t (move t i) = true := by
  have h := ixOK (2*t+i) (by omega)
  dsimp only at h
  rw [show (2*t+i)/2 = t by omega, show (2*t+i)%2 = i by omega] at h
  exact h

lemma perm5 {t a b e : ℕ} (ht : t < 14) {p : Equiv.Perm (Fin 5)}
    (hp : auto (rootOf 5 t) p) (ha : a < 32) (hb : b < 32) (he : e < 2) :
    f5 t a b e = f5 t (permV p a) (permV p b) e := by
  rw [path_perm ht hp ha, path_perm ht hp hb]
  suffices ∀ n w a b, a < 32 → b < 32 →
      f5 t a b e = f5 t (walk t n w a) (walk t n w b) e from this _ _ _ _ ha hb
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro w a b ha hb
    rw [walk, walk]
    split
    · rfl
    have h := move_inv ht (Nat.mod_lt (w-1) (by decide : 0 < 2))
    simp only [inv5, eachBelow_iff, beq_iff_eq] at h
    exact (h _ ha _ hb _ he).trans (ih _ _ _ (move_lt _ _ _) (move_lt _ _ _))

end U9.Eval

/- ## Passing from ordered observations to functions on subsets -/
namespace U9.Eval
open Local SimpleGraph Finset

open scoped Classical in
noncomputable def selectVal (P : ℕ → Prop) : ℕ :=
  if h : ∃ x, good x = true ∧ P x then h.choose else vec 0

lemma select_good (P : ℕ → Prop) : good (selectVal P) = true := by
  rw [selectVal]
  split
  · rename_i h
    exact h.choose_spec.1
  exact vec_ok (by decide)

lemma select_eq {P : ℕ → Prop} {x : ℕ} (hx : good x = true) (hp : P x)
    (hu : ∀ y, P y → y = x) : selectVal P = x := by
  have h : ∃ y, good y = true ∧ P y := ⟨x,hx,hp⟩
  rw [selectVal, dif_pos h]
  exact hu _ h.choose_spec.2

lemma triples {f : V → V → V → ℕ}
    (h : ∀ a b c, f a b c = f b a c) (g : ∀ a b c, f a b c = f a c b)
    {a b c x y z : V} (e : ({x,y,z} : S25) = {a,b,c}) (hc : ({a,b,c} : S25).card = 3) :
    f x y z = f a b c := by
  have h₁ : x ∈ ({a,b,c} : S25) := by rw [← e]; simp
  have h₂ : y ∈ ({a,b,c} : S25) := by rw [← e]; simp
  have h₃ : z ∈ ({a,b,c} : S25) := by rw [← e]; simp
  have hd : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    rw [← e] at hc
    have sm (u v : V) : ({u,v} : S25).card ≤ 2 := by
      have hh := card_insert_le u ({v} : S25)
      simp only [card_singleton] at hh
      exact hh
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      rw [insert_idem] at hc
      exact absurd hc (ne_of_lt (lt_of_le_of_lt (sm _ _) (by decide)))
    · rintro rfl
      rw [insert_comm, Finset.insert_eq_of_mem (mem_singleton_self _)] at hc
      exact absurd hc (ne_of_lt (lt_of_le_of_lt (sm _ _) (by decide)))
    · rintro rfl
      rw [Finset.insert_eq_of_mem (mem_singleton_self _)] at hc
      exact absurd hc (ne_of_lt (lt_of_le_of_lt (sm _ _) (by decide)))
  simp only [mem_insert, mem_singleton] at h₁ h₂ h₃
  have hab := h a b c
  have hac := g a b c
  have hbc := g b a c
  have hca := h a c b
  have hcb := h b c a
  grind

lemma pairs {f : V → V → ℕ} (h : ∀ a b, f a b = f b a)
    {a b x y : V} (e : ({x,y} : S25) = {a,b}) : f x y = f a b := by
  have h₁ : x ∈ ({a,b} : S25) := by rw [← e]; simp
  have h₂ : y ∈ ({a,b} : S25) := by rw [← e]; simp
  have h₃ : a ∈ ({x,y} : S25) := by rw [e]; simp
  have h₄ : b ∈ ({x,y} : S25) := by rw [e]; simp
  simp only [mem_insert, mem_singleton] at h₁ h₂ h₃ h₄
  have := h a b
  grind

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def v3 (t : ℕ) (e : Fin 3 ↪ V) (a b c : V) :=
  vec (f3 t (links G e a) (links G e b) (links G e c)
    (bit3 (decide (G.Adj a b)) (decide (G.Adj a c)) (decide (G.Adj b c))))

def v5 (t : ℕ) (e : Fin 5 ↪ V) (a b : V) :=
  vec (f5 t (links G e a) (links G e b) (decide (G.Adj a b)).toNat)

noncomputable def val3 (t : ℕ) (e : Fin 3 ↪ V) (A : S25) :=
  selectVal fun x => ∃ a b c : V, ({a,b,c} : S25) = A ∧ x = v3 G t e a b c

noncomputable def val5 (t : ℕ) (e : Fin 5 ↪ V) (A : S25) :=
  selectVal fun x => ∃ a b : V, ({a,b} : S25) = A ∧ x = v5 G t e a b

lemma val3_eq {t : ℕ} (ht : t < 3) (e : Fin 3 ↪ V) (a b c : V)
    (hc : ({a,b,c} : S25).card = 3) :
    val3 G t e {a,b,c} = v3 G t e a b c := by
  unfold val3
  have h (x y z : V) := sw3 ht (links_lt G e x) (links_lt G e y) (links_lt G e z)
    (decide (G.Adj x y)) (decide (G.Adj x z)) (decide (G.Adj y z))
  apply select_eq (vec_ok (h a b c).1.1) ⟨a,b,c,rfl,rfl⟩
  rintro _ ⟨x,y,z,he,rfl⟩
  apply triples (f := v3 G t e) _ _ he hc
  · intro i j k
    simp only [v3, G.adj_comm j i]
    exact congrArg vec (h i j k).1.2
  · intro i j k
    simp only [v3, G.adj_comm k j]
    exact congrArg vec (h i j k).2

lemma val5_eq {t : ℕ} (ht : t < 14) (e : Fin 5 ↪ V) (a b : V) :
    val5 G t e {a,b} = v5 G t e a b := by
  unfold val5
  have h (x y : V) := sw5 ht (links_lt G e x) (links_lt G e y) (decide (G.Adj x y))
  apply select_eq (vec_ok (h a b).1) ⟨a,b,rfl,rfl⟩
  rintro _ ⟨x,y,he,rfl⟩
  apply pairs (f := v5 G t e) _ he
  intro i j
  simp only [v5, G.adj_comm j i]
  exact congrArg vec (h i j).2

end U9.Eval

/- ## The two square contributions have nonnegative global sums -/
namespace U9.Eval
open Local SimpleGraph Finset

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def realizes {k : ℕ} (h : ℕ) (e : Fin k ↪ V) :=
  ∀ i j, G.Adj (e i) (e j) ↔ edgeBit h i.val j.val = true

lemma ordered_lift {k : ℕ} (hk : k ≤ 9) (hd : k = 3 ∨ k = 5)
    (f : Adj → ℤ) (B : ℕ → (Fin k ↪ V) → S25 → ℤ)
    (pos : ∀ h e, canon k h = true → realizes G h e →
      0 ≤ ∑ S ∈ (univ.powersetCard 9).filter (univ.map e ⊆ ·), B h e S)
    (eq : ∀ (w : Fin 9 ↪ V) (e : Fin k ↪ V) (q : Equiv.Perm (Fin k)),
      (∀ i, firstRoots hk w i = e (q i)) →
      auto (root (ofGraph (G.comap w)) k) q →
      canon k (root (ofGraph (G.comap w)) k) = true →
      B (root (ofGraph (G.comap w)) k) e (univ.map w) = f (ofGraph (G.comap w))) :
    LiftRoot k valid (fun H => f (ofGraph H)) G := by
  apply liftRoot_of_presented
  intro R hR u₀ p₀ hv₀ he₀
  let w₀ := p₀.toEmbedding.trans u₀
  let e₀ := firstRoots hk w₀
  have hr₀ : univ.map e₀ = R := by
    unfold e₀
    rw [firstRoots_range, ← Finset.map_map]
    exact he₀
  let h := root (ofGraph (G.comap w₀)) k
  have hh : canon k h = true := hv₀
  refine ⟨B h e₀, ?_, ?_⟩
  · rw [← hr₀]
    exact pos _ _ hh (root_graph G hk w₀)
  intro u p hv he
  let w := p.toEmbedding.trans u
  have hr : univ.map (firstRoots hk w) = R := by
    rw [firstRoots_range, ← Finset.map_map]
    exact he
  obtain ⟨hs, q, hq, hauto⟩ :=
    orient (canon := canon k) G hk (canon_unique hd) w₀ w (hr₀.trans hr.symm) hh hv
  have hU : univ.map u = univ.map w := by
    unfold w
    rw [← Finset.map_map, Finset.map_univ_equiv]
  change B (root (ofGraph (G.comap w₀)) k) e₀ (univ.map u) ≤ f (ofGraph (G.comap w))
  rw [hU, hs]
  rw [hs] at hauto
  exact le_of_eq (eq w e₀ q hq hauto hv)

lemma obs3_perm {t : ℕ} (ht : t < 3) (w : Fin 9 ↪ V)
    (e : Fin 3 ↪ V) (q : Equiv.Perm (Fin 3))
    (he : ∀ i, firstRoots (by decide : 3 ≤ 9) w i = e (q i))
    (ha : auto (rootOf 3 t) q) (i : Fin 20) :
    val3 G t e ((ext3 i).map w) = obs3 (ofGraph (G.comap w)) t i.val := by
  have hm : (ext3 i).map w = {(w (ix30 i)), (w (ix31 i)), (w (ix32 i))} := by
    change ({(ix30 i), (ix31 i), (ix32 i)} : Finset (Fin 9)).map w = _
    simp only [map_insert, map_singleton]
  have hc : ({(w (ix30 i)), (w (ix31 i)), (w (ix32 i))} : S25).card = 3 := by rw [← hm, card_map, ext3_card]
  rw [obs3_index, probe3, hm, val3_eq G ht e (w (ix30 i)) (w (ix31 i)) (w (ix32 i)) hc]
  simp only [← links_neigh G (by decide : 3 ≤ 9) w, ofGraph_adj G w, Fin.ofNat_val_eq_self,
    links_perm G e _ q he, v3]
  exact congrArg vec (perm3 ht ha (links_lt G e (w (ix30 i))) (links_lt G e (w (ix31 i))) (links_lt G e (w (ix32 i))) (bit3_lt _ _ _))

lemma square_lift3 : LiftRoot 3 valid (fun H => score3 (ofGraph H)) G := by
  apply ordered_lift G (k := 3) (by decide) (by decide) score3
    (fun h e S => gramScore 3 (univ.map e) S (val3 G (tag 3 h) e))
  · intro h e _ _
    exact gramScore_nonneg (by simp) _ (fun _ => select_good _)
  intro w e q he ha hc
  have hr : univ.map e = univ.map (firstRoots (by decide : 3 ≤ 9) w) := by
    have h : firstRoots (by decide : 3 ≤ 9) w = q.toEmbedding.trans e :=
      Function.Embedding.ext he
    rw [h, ← Finset.map_map, map_univ_equiv]
  rw [hr, gramScore_reindex (by decide : 3 ≤ 9) w _ ext3 ext3_index, score3_eq]
  have hp := obs3_perm G (tag_lt3 hc) w e q he (by rw [tag_eq hc]; exact ha)
  simp_rw [hp]

lemma obs5_perm {t : ℕ} (ht : t < 14) (w : Fin 9 ↪ V)
    (e : Fin 5 ↪ V) (q : Equiv.Perm (Fin 5))
    (he : ∀ i, firstRoots (by decide : 5 ≤ 9) w i = e (q i))
    (ha : auto (rootOf 5 t) q) (i : Fin 6) :
    val5 G t e ((ext5 i).map w) = obs5 (ofGraph (G.comap w)) t i.val := by
  have hm : (ext5 i).map w = {(w (ix50 i)), (w (ix51 i))} := by
    change ({(ix50 i), (ix51 i)} : Finset (Fin 9)).map w = _
    simp only [map_insert, map_singleton]
  rw [obs5_index, probe5, hm, val5_eq G ht e (w (ix50 i)) (w (ix51 i))]
  simp only [← links_neigh G (by decide : 5 ≤ 9) w, ofGraph_adj G w, Fin.ofNat_val_eq_self,
    links_perm G e _ q he, v5]
  exact congrArg vec (perm5 ht ha (links_lt G e (w (ix50 i))) (links_lt G e (w (ix51 i))) (bit_lt _))

lemma square_lift5 : LiftRoot 5 valid (fun H => score5 (ofGraph H)) G := by
  apply ordered_lift G (k := 5) (by decide) (by decide) score5
    (fun h e S => gramScore 2 (univ.map e) S (val5 G (tag 5 h) e))
  · intro h e _ _
    exact gramScore_nonneg (by simp) _ (fun _ => select_good _)
  intro w e q he ha hc
  have hr : univ.map e = univ.map (firstRoots (by decide : 5 ≤ 9) w) := by
    have h : firstRoots (by decide : 5 ≤ 9) w = q.toEmbedding.trans e :=
      Function.Embedding.ext he
    rw [h, ← Finset.map_map, map_univ_equiv]
  rw [hr, gramScore_reindex (by decide : 5 ≤ 9) w _ ext5 ext5_index, score5_eq]
  have hp := obs5_perm G (tag_lt5 hc) w e q he (by rw [tag_eq hc]; exact ha)
  simp_rw [hp]

end U9.Eval

/- ## Ordered adjacency counts on two-vertex extensions -/

namespace U9.Eval
open Local Finset SimpleGraph

def pairSamples (R : Finset V) :=
  (univ.powersetCard 9).filter (R ⊆ ·)

lemma countOne (R : Finset V) (hr : R.card = 7) (f : V → ℤ) :
    (∑ S ∈ pairSamples R, ∑ x ∈ S \ R, f x) = 17 * ∑ x ∈ univ \ R, f x := by
  have h (S : Finset V) : S \ R = (univ \ R).filter (· ∈ S) := by
    ext
    simp [and_comm]
  conv_lhs =>
    arg 2
    ext S
    rw [h, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hn : x ∉ R := (mem_sdiff.mp hx).2
  have hc : (insert x R).card = 8 := by rw [card_insert_of_notMem hn, hr]
  have hi : (pairSamples R).filter (x ∈ ·) = (univ.powersetCard 9).filter (insert x R ⊆ ·) := by
    ext
    simp only [pairSamples, mem_filter, insert_subset_iff]
    first | exact and_right_comm | simp only [and_assoc, and_left_comm, and_comm]
  rw [← sum_filter, hi, sum_const, card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega),
    card_univ, Fintype.card_fin, hc, nsmul_eq_mul]
  norm_num [Nat.choose]

lemma countTwo (R : Finset V) (hr : R.card = 7) (w : V → V → ℤ)
    (diag : ∀ i, w i i = 0) :
    (∑ S ∈ pairSamples R, ∑ x ∈ S \ R, ∑ y ∈ S \ R, w x y) =
    ∑ x ∈ univ \ R, ∑ y ∈ univ \ R, w x y := by
  let T := univ \ R
  have h (S : Finset V) : (S \ R) ×ˢ (S \ R) =
      (T ×ˢ T).filter (fun v => v.1 ∈ S ∧ v.2 ∈ S) := by
    ext ⟨x,y⟩
    simp only [T, mem_filter, mem_product, mem_sdiff, mem_univ, true_and]
    first | exact and_right_comm | simp only [and_assoc, and_left_comm, and_comm]
  simp_rw [← sum_product' (f := w)]
  conv_lhs =>
    arg 2
    ext S
    rw [h, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ⟨x,y⟩ hx => ?_
  by_cases he : x = y
  · subst y
    simp [diag]
  obtain ⟨hx,hy⟩ := mem_product.mp hx
  have hn : x ∉ R := (mem_sdiff.mp hx).2
  have hm : y ∉ R := (mem_sdiff.mp hy).2
  have hc : (insert x (insert y R)).card = 9 := by
    rw [card_insert_of_notMem (by simp [he,hn]), card_insert_of_notMem hm, hr]
  have hi : (pairSamples R).filter (fun S => x ∈ S ∧ y ∈ S) =
      (univ.powersetCard 9).filter (insert x (insert y R) ⊆ ·) := by
    ext
    simp only [pairSamples, mem_filter, insert_subset_iff]
    first | exact and_right_comm | simp only [and_assoc, and_left_comm, and_comm]
  change (∑ S ∈ pairSamples R, if x ∈ S ∧ y ∈ S then w x y else 0) = w x y
  rw [← sum_filter, hi, sum_const, card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega),
    card_univ, Fintype.card_fin, hc, nsmul_eq_mul]
  norm_num

/- There are 153 samples containing a fixed seven-set. Each outside vertex is
seen in 17 of them. The ordered loss counts a crossing edge twice, hence the
coefficient 18 = 2 * 153 / 17 when summing over just one direction. -/
def pairScore (R S : Finset V) (w : V → V → ℤ) (b : ℕ) :=
  (∑ i ∈ R, ∑ j ∈ R, w i j) - 2 * b +
    18 * (∑ x ∈ S \ R, ∑ i ∈ R, w i x) + 153 * (∑ i ∈ S \ R, ∑ j ∈ S \ R, w i j)

lemma countScore (R : Finset V) (hr : R.card = 7) (w : V → V → ℤ) (b : ℕ)
    (sym : ∀ i j, w i j = w j i) (diag : ∀ i, w i i = 0) :
    (∑ S ∈ pairSamples R, pairScore R S w b) = 153 * ((∑ i, ∑ j, w i j) - 2 * b) := by
  have h : (pairSamples R).card = 153 := by
    rw [pairSamples, card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega),
      card_univ, Fintype.card_fin, hr]
    decide
  unfold pairScore
  rw [sum_add_distrib, sum_add_distrib, sum_const, h, nsmul_eq_mul, ← mul_sum, ← mul_sum,
    countOne R hr, countTwo R hr w diag]
  have splitW (i : V) : ∑ j, w i j = (∑ j ∈ univ \ R, w i j) + ∑ j ∈ R, w i j :=
    (sum_sdiff (subset_univ R)).symm
  have flip : (∑ i ∈ R, ∑ j ∈ univ \ R, w i j) =
      ∑ j ∈ univ \ R, ∑ i ∈ R, w i j := sum_comm
  have flip2 : (∑ i ∈ univ \ R, ∑ j ∈ R, w i j) =
      ∑ j ∈ univ \ R, ∑ i ∈ R, w i j :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => sym i j
  rw [← sum_sdiff (f := fun i => ∑ j, w i j) (subset_univ R)]
  simp_rw [splitW, sum_add_distrib]
  rw [flip, flip2]
  ring

def cost7 (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (i j : V) : ℤ :=
  if G.Adj i j ∧ c i = c j then 1 else 0

lemma cost7_symm (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (i j : V) :
    cost7 G c i j = cost7 G c j i := by
  unfold cost7
  simp only [G.adj_comm i j, eq_comm (a := c i)]

lemma cost7_diag (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (i : V) :
    cost7 G c i i = 0 := by simp [cost7]

end U9.Eval
