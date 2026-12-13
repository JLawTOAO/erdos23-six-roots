-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import TwentyOne
import Ready22
import EdgeCenters
namespace SixRoots.Pivot
open Finset Side
open scoped Classical
variable {G : Graph} {X Y : S}

theorem Case.three_false (f : Case G X Y 3) (low : 19 ≤ Seven.beta G) : False := by
  have z {A B : S} (g : Case G A B 3) (sx : A.card = 12) (sy : B.card = 13) : False := by
    by_cases yes : ∃ i ∈ B, Ready G B A i
    · exact g.ready_three_false sx sy low yes
    · exact g.unready3 sx sy yes
  have a := f.balanced3
  have b := f.size
  rcases (show Y.card = 12 ∨ Y.card = 13 by omega) with h|h
  · exact z f.turn h (by omega)
  · exact z f (by omega) h

theorem through22 (G : Graph) (tf : G.CliqueFree 3) (low : Seven.beta G ≤ 22) : Has G 6 := by
  by_contra bad
  obtain ⟨_,_,f⟩ := extractCase tf bad (lowDegree tf bad) (k:=3) (by omega)
  apply f.three_false
  by_contra! m
  exact bad (through21 G tf (by omega))

theorem compress22 (G : Graph) (tf : G.CliqueFree 3)
    (h : ∃ c : V → Bool, ordered G c ≤ 44) : Has G 6 := by
  obtain ⟨c,v⟩ := h
  rw [exact_loss] at v
  have t := Seven.beta_le G c
  exact through22 G tf (by omega)

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.three_false
#print axioms SixRoots.Pivot.through22
#print axioms SixRoots.Pivot.compress22
