-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import TwentyTwo
import CapSum
import EdgeEnd
namespace SixRoots.Pivot
open Finset Side Greedy
open scoped Classical
variable {G : Graph} {X Y : S}

theorem Case.two_false (f : Case G X Y 2) (bad : ¬ Has G 6)
    (beta : Seven.beta G = 23) : False := by
  have z {A B : S} (g : Case G A B 2) (sx : A.card = 12) (sy : B.card = 13) : False := by
    by_cases few : inc G A A ≤ 14
    · exact g.light2 bad beta sx sy few
    have t := g.opt
    have u := Pair.sizeE G A
    by_cases yes : ∃ i ∈ B, Ready G B A i
    · obtain ⟨i,hi,r⟩ := yes
      have b : Base G B A i := ⟨g.turn,bad,beta,sx,hi,r⟩
      exact b.impossible (by omega)
    exact g.unready2 bad beta sx sy yes
  have a := f.balanced2 bad beta
  have b := f.size
  rcases (show Y.card = 12 ∨ Y.card = 13 by omega) with h|h
  · exact z f.turn h (by omega)
  · exact z f (by omega) h

theorem through23 (G : Graph) (tf : G.CliqueFree 3) (low : Seven.beta G ≤ 23) : Has G 6 := by
  by_contra bad
  obtain ⟨_,_,f⟩ := extractCase tf bad (lowDegree tf bad) (k:=2) (by omega)
  apply f.two_false bad
  by_contra! m
  exact bad (through22 G tf (by omega))

theorem compress23 (G : Graph) (tf : G.CliqueFree 3)
    (h : ∃ c : V → Bool, ordered G c ≤ 46) : Has G 6 := by
  obtain ⟨c,v⟩ := h
  rw [exact_loss] at v
  have t := Seven.beta_le G c
  exact through23 G tf (by omega)

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.two_false
#print axioms SixRoots.Pivot.through23
#print axioms SixRoots.Pivot.compress23
