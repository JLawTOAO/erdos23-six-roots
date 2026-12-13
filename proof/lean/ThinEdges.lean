-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import TriPivot
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y T Q : S} {k : ℕ}

theorem Frame.mantel (f : Frame G X Y k) (T : S) : 2*inc G T T ≤ T.card*T.card := by
  by_cases h : T.Nonempty
  · obtain ⟨v,a,m⟩ := exists_max_image T (d G T) h
    let N := nb G T v
    have ind : Free G N := by
      intro x b y c e
      exact f.tf {v,x,y} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(mem_filter.mp b).2,(mem_filter.mp c).2,e⟩)
    have sub : N ⊆ T := filter_subset _ _
    have cap := sum_cap G (X:=T \ N) (m:=N.card) (Y:=T) fun x hx => m x (mem_sdiff.mp hx).1
    have r := insideFree G sub ind
    have s := pieces G T sub
    have count : N.card + (T \ N).card = T.card := by
      rw [card_sdiff_of_subset sub]
      have u := card_le_card sub
      omega
    have p : 4*((T \ N).card*N.card) ≤ T.card*T.card := by
      have q : 0 ≤ ((N.card : ℤ) - ((T \ N).card : ℤ))^2 := sq_nonneg _
      have eq : 4*(((T \ N).card : ℤ)*N.card) + ((N.card : ℤ) - ((T \ N).card : ℤ))^2 =
          (N.card + ((T \ N).card : ℤ))*(N.card + ((T \ N).card : ℤ)) := by ring
      have w : ((4*((T \ N).card*N.card) : ℕ) : ℤ) ≤
          (((N.card+(T \ N).card)*(N.card+(T \ N).card) : ℕ) : ℤ) := by
        push_cast
        omega
      rw [count] at w
      omega
    omega
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp [inc]

theorem split_inc (G : Graph) (s : Q ⊆ T) :
    inc G T T + inc G Q Q =
      2*inc G Q T + inc G (T \ Q) (T \ Q) := by
  have a := pieces G T s
  have b := pieces G Q s
  have c := pieces G (T \ Q) s
  rw [sym G T Q,sym G (T \ Q) Q] at b
  rw [sym G T (T \ Q)] at c
  omega

/-- Deleting the q exceptional vertices leaves a matching.
Together with the 15-edge bound this limits the surplus over p+q. -/
theorem Frame.thin (f : Frame G X Y k) (s : Q ⊆ T) (few : inc G T T ≤ 30)
    (cap : ∀ j ∈ Q, d G T j ≤ 5)
    (good : ∀ j ∈ T \ Q, d G (T \ Q) j ≤ 1) :
    inc G T T ≤ 2*T.card + 2*Q.card + 8 := by
  have a := sum_cap G cap
  have b := sum_cap G good
  have c := split_inc G s
  have e := card_le_card s
  rw [card_sdiff_of_subset s] at b
  by_cases l : T.card ≤ 7
  · have m := f.mantel T
    interval_cases (T.card) <;> omega
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Frame.mantel
#print axioms SixRoots.Pivot.split_inc
#print axioms SixRoots.Pivot.Frame.thin
