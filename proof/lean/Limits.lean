-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Shift
/-! Structural constraints for a counterexample. The two global degree bounds are
explicit here and will be discharged independently. -/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y U : S} {k : ℕ}

structure Caps (G : Graph) : Prop where
  vertex : ∀ i, d G univ i ≤ 11
  edge : ∀ i j, G.Adj i j → d G univ i + d G univ j ≤ 19

structure Case (G : Graph) (X Y : S) (k : ℕ)  : Prop extends Frame G X Y k where
  caps : Caps G
  many : 91 ≤ G.edgeFinset.card
  high : 66+k ≤ inc G X Y
  loss : Seven.beta G + k ≤ 25

theorem Case.turn (f : Case G X Y k) : Case G Y X k :=
  ⟨f.rev,f.caps,f.many,by rw [sym]; exact f.high,f.loss⟩

theorem Case.swap (f : Case G X Y k) (s : U ⊆ X) (ind : Free G U)
    (zero : ∀ x ∈ U, gap G X Y x = 0) : Case G (X \ U) (Y ∪ U) k := by
  have a := f.shift s ind zero
  refine ⟨a,f.caps,f.many,?_,f.loss⟩
  have b := f.cross
  have c := a.cross
  have d' := f.high
  omega

theorem Frame.total (f : Frame G X Y k) (i : V) :
    d G univ i = d G X i + d G Y i := by
  rw [← plus G i f.dis, f.all]

theorem Case.cap11 (f : Case G X Y k) (i : V) : d G X i + d G Y i ≤ 11 :=
  (f.total i).symm.trans_le (f.caps.vertex i)

theorem Case.cap19 (f : Case G X Y k) {i j : V} (e : G.Adj i j) :
    d G X i + d G Y i + (d G X j + d G Y j) ≤ 19 := by
  rw [← f.total i,← f.total j]
  exact f.caps.edge i j e

theorem Frame.pure (f : Frame G X Y k) {i : V} (h : i ∈ X)
    (tight : gap G X Y i + 6 = Y.card) : d G X i = 0 := by
  by_contra! w
  obtain ⟨j,a⟩ := card_pos.mp (Nat.pos_of_ne_zero w)
  obtain ⟨u,v⟩ := mem_filter.mp a
  have b := f.adjacent h u v
  omega

theorem Frame.smallProduct (f : Frame G X Y k) {i j : V} (hi : i ∈ X) (hj : j ∈ X)
    (e : G.Adj i j)
    (small : (Y.card ≤ 10 + gap G X Y i ∧ 4 ≤ k) ∨
      (Y.card ≤ 9 + gap G X Y i ∧ 2 ≤ k) ∨
      (Y.card ≤ 8 + gap G X Y i ∧ 1 ≤ k) ∨ Y.card ≤ 7 + gap G X Y i) :
    6 + d G Y i + gap G X Y j ≤ Y.card := by
  apply f.localBound hi hj e
  intro r M h
  have a : r ≤ 4 := by omega
  interval_cases r <;> omega

theorem Case.ct (f : Case G X Y 4) {i : V} (hi : i ∈ X) (small : Y.card ≤ 12) :
    d G Y i ≤ 6 := by
  have v := f.cap11 i
  have w := f.dg hi
  by_cases h : d G X i = 0
  · have e := f.limit hi
    omega
  obtain ⟨j,a⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨u,z⟩ := mem_filter.mp a
  by_cases low : gap G X Y i ≤ 1
  · omega
  have t := f.smallProduct hi u z (by omega)
  omega

theorem Case.five (f : Case G X Y 4) {i : V} (hi : i ∈ X) (small : Y.card ≤ 11) :
    d G Y i ≤ 5 := by
  have v := f.cap11 i
  have w := f.dg hi
  by_cases h : d G X i = 0
  · have e := f.limit hi
    omega
  obtain ⟨j,a⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨u,z⟩ := mem_filter.mp a
  by_cases low : gap G X Y i = 0
  · omega
  have t := f.smallProduct hi u z (by omega)
  omega

theorem Case.four (f : Case G X Y 4) {i : V} (hi : i ∈ X) (small : Y.card ≤ 10) :
    d G Y i ≤ 4 := by
  by_cases h : d G X i = 0
  · have e := f.limit hi
    have w := f.dg hi
    omega
  obtain ⟨j,a⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨u,z⟩ := mem_filter.mp a
  have t := f.smallProduct hi u z (by omega)
  omega

theorem Case.eleven (f : Case G X Y 4) : 11 ≤ Y.card := by
  by_contra! h
  have b := sum_le_sum (s:=X) fun i hi => f.four hi (by omega)
  rw [sum_d,sum_const,smul_eq_mul] at b
  have e := f.high
  have a := f.size
  have c := f.rev.seven
  have g : 8 ≤ Y.card := by
    by_contra! l
    have sub : inc G X Y ≤ X.card * 1 := by
      rw [← sum_d]
      have q : ∀ i ∈ X, d G Y i ≤ 1 := by
        intro i hi
        by_cases z : d G X i = 0
        · have x := f.dg hi
          have y := f.limit hi
          omega
        obtain ⟨j,r⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
        obtain ⟨u,v⟩ := mem_filter.mp r
        have x := f.smallProduct hi u v (by omega)
        omega
      simpa only [sum_const,smul_eq_mul] using sum_le_sum q
    omega
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.turn
#print axioms SixRoots.Pivot.Case.swap
#print axioms SixRoots.Pivot.Frame.smallProduct
#print axioms SixRoots.Pivot.Case.ct
#print axioms SixRoots.Pivot.Case.five
#print axioms SixRoots.Pivot.Case.four
#print axioms SixRoots.Pivot.Case.eleven
