-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Ordinary23
import EdgeOrdinary
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y U : S}

theorem Case.balanced2 (f : Case G X Y 2) (bad : ¬Has G 6) (beta : Seven.beta G = 23) :
    12 ≤ Y.card ∧ Y.card ≤ 13 := by
  have e {A B : S} (g : Case G A B 2) : 12 ≤ B.card := by
    have v := g.eleven2
    by_contra! n
    have m : B.card = 11 := by omega
    exact g.ordinaryImpossible m (fun _ h => g.ordinary2 bad beta m h)
  have a := e f
  have b := e f.turn
  have c := f.size
  omega

theorem Case.tight2 (f : Case G X Y 2) (bad : ¬Has G 6) (beta : Seven.beta G = 23)
    (s : U ⊆ X) (ind : Free G U) (zero : ∀ i ∈ U, gap G X Y i = 0) :
    U.card+12 ≤ X.card := by
  have a := ((f.swap s ind zero).turn.balanced2 bad beta).1
  rw [card_sdiff_of_subset s] at a
  omega

theorem Case.strict2 (f : Case G X Y 2) (bad : ¬Has G 6) (beta : Seven.beta G = 23)
    (sx : X.card = 12) {i : V} (h : i ∈ X) : 0 < gap G X Y i := by
  by_contra! low
  have a := f.tight2 bad beta (singleton_subset_iff.mpr h) (by simp [Free])
    (by simpa using (Nat.eq_zero_of_le_zero low))
  rw [card_singleton] at a
  omega

theorem Case.ct2 (f : Case G X Y 2) (sz : Y.card = 12) {i : V} (hi : i ∈ X) :
    d G Y i ≤ 6 := by
  have v := f.cap11 i
  have w := f.dg hi
  by_cases h : d G X i = 0
  · have e := f.limit hi
    omega
  obtain ⟨j,a⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨u,z⟩ := mem_filter.mp a
  by_cases low : gap G X Y i ≤ 2
  · omega
  have t := f.smallProduct hi u z (by omega)
  omega

theorem Case.seven2 (f : Case G X Y 2) (sz : Y.card = 13) {i : V} (hi : i ∈ X) :
    d G Y i ≤ 7 := by
  have v := f.cap11 i
  have w := f.dg hi
  by_cases h : d G X i = 0
  · have e := f.limit hi
    omega
  obtain ⟨j,a⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨u,z⟩ := mem_filter.mp a
  by_cases low : gap G X Y i ≤ 3
  · omega
  have t := f.smallProduct hi u z (by omega)
  omega
end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.balanced2
#print axioms SixRoots.Pivot.Case.tight2
#print axioms SixRoots.Pivot.Case.strict2
#print axioms SixRoots.Pivot.Case.ct2
#print axioms SixRoots.Pivot.Case.seven2
