-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Compress21
import HighConclusion
namespace SixRoots.Pivot
open Finset Greedy
open scoped Classical
variable {G : Graph}

theorem lowDegree (tf : G.CliqueFree 3) (bad : ¬ Has G 6) (i : V) : d G univ i ≤ 11 := by
  by_contra! h
  exact bad (high_has tf h)

theorem through21 (G : Graph) (tf : G.CliqueFree 3) (h : Seven.beta G ≤ 21) : Has G 6 := by
  by_contra bad
  exact bad (bounded21 G tf (lowDegree tf bad) h)

theorem compress21 (G : Graph) (tf : G.CliqueFree 3)
    (h : ∃ c : V → Bool, ordered G c ≤ 42) : Has G 6 := by
  by_contra bad
  exact bad (budget21 G tf (lowDegree tf bad) h)

end SixRoots.Pivot
#print axioms SixRoots.Pivot.lowDegree
#print axioms SixRoots.Pivot.through21
#print axioms SixRoots.Pivot.compress21
