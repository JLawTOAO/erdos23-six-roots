-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import URules
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole
def margin : ℕ := 38011242656052426746880

def decisive (m : ℕ) : Bool :=
  let g := inflate m
  matOK m g && (eachBelow 84 fun i => permOK 3 g i (pres3 g i)) &&
    (eachBelow 126 fun i => permOK 5 g i (pres5 g i)) &&
    decide (leftScore g + margin ≤ rightScore g)

def strongCheck (i : ℕ) : Bool := decisive (maskAt cat9 i)

lemma ordinary_of_strong (hall : ∀ i < 1897, strongCheck i = true) :
    ∀ i < 1897, checkGraph i = true := by
  intro i hi
  have h := hall i hi
  simp only [strongCheck,decisive,checkGraph,localCheck,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  have a := h.2
  unfold margin at a
  exact ⟨h.1,by omega⟩
end Whole
#print axioms Whole.ordinary_of_strong
