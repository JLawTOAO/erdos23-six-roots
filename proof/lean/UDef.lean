-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UGrams
/-!
Adapted from wcwishson #269742 and the earlier seven-reference implementation.
New two-kind row format for Jeremy Lawrence's universal six-root problem.
The last root is always omitted. Attachment charges include the hit
between that root and the outside vertex.
-/
namespace U9.Eval
open Local

def cWeight (r : ℕ) := Nat.shiftRight r 2069
def isCut (r : ℕ) := r.testBit 2068
def cColors (r : ℕ) := rawField r 1 127 2054
def cInside (r : ℕ) := rawField r 1 63 2048
def cK (r : ℕ) := rawField r 1 1048575 2048
def cVal (r x : ℕ) := rawField r 16 65535 x
def cAttach (r x : ℕ) := Nat.shiftRight (cVal r x) 1
def cBit (r x : ℕ) := Nat.land (cVal r x) 1
def cOutside (r x : ℕ) : Bool := cBit r x == 1

def cross (r x y e : ℕ) :=
  if cOutside r x == cOutside r y then e else if x%64 == y%64 then 2 else 0

def cPay (r x y e : ℕ) :=
  Nat.mul (cWeight r) (Nat.add (cInside r)
    (Nat.add (Nat.mul 18 (Nat.add (cAttach r x) (cAttach r y)))
      (Nat.mul 306 (cross r x y e))))

def cutGain (r x y e : ℕ) : ℤ := (cPay r x y e : ℤ) - 52 * cWeight r

def cEdge (t a b e i j : ℕ) : Bool :=
  if i < 5 then
    if j < 5 then edgeBit (rootOf 5 t) i j else (if j = 5 then a else b).testBit i
  else if j < 5 then (if i = 5 then a else b).testBit j
  else i != j && e == 1

def validCut (t a b e r : ℕ) : Bool :=
  (cInside r == sumN 7 fun i => sumN 7 fun j =>
    if cEdge t a b e i j && ((cColors r).testBit i == (cColors r).testBit j) then 1 else 0) &&
  eachBelow 128 fun x =>
    cAttach r x == sumN 7 fun i =>
      (if x.testBit i && ((cColors r).testBit i == cOutside r x) then 1 else 0) +
      (if i == 6 && (x%64 == b + 32*e) && ((cColors r).testBit i != cOutside r x)
       then 2 else 0)

end U9.Eval
