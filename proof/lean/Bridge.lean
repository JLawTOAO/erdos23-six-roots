-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @lastguru-net, Left to Solve #271492. See NOTICE.
import C90Proof
import RootTheory
/-! Loss, the lowest-density case and directed incidence counts. -/
open Finset SimpleGraph
open scoped Classical

namespace Seven
open SixRoots
def monoGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ c i = c j
  symm := ⟨fun _ _ a => ⟨a.1.symm,a.2.symm⟩⟩
  loopless := ⟨fun _ a => G.loopless.irrefl _ a.1⟩

noncomputable def loss (G : SimpleGraph V) (c : V → Bool) : ℕ :=
  (monoGraph G c).edgeFinset.card

noncomputable def beta (G : SimpleGraph V) : ℕ :=
  (univ.image (loss G)).min' (univ_nonempty.image _)
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem beta_le (c : V → Bool) : beta G ≤ loss G c :=
  min'_le _ _ (mem_image_of_mem _ (mem_univ c))

end Seven

namespace SixRoots
open scoped Classical

theorem through90 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (h : G.edgeFinset.card ≤ 90) : Has G 6 := by
  apply cert_iff.mpr
  apply Six89.sparse_six90 G tf
  rw [SixDense.ordered_edges]
  omega

end SixRoots
namespace SixRoots
open Finset
open scoped Classical
namespace Greedy

noncomputable def inc (G : SimpleGraph V) (X Y : S) : ℕ :=
  ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then 1 else 0

theorem sym (G : SimpleGraph V) (X Y : S) : inc G X Y = inc G Y X := by
  unfold inc
  rw [sum_comm]
  simp only [SimpleGraph.adj_comm]

theorem mono {G : SimpleGraph V} {X Y U W : S} (h : X ⊆ U) (i : Y ⊆ W) :
    inc G X Y ≤ inc G U W := by
  unfold inc
  refine le_trans ?_ (sum_le_sum_of_subset h)
  exact sum_le_sum fun x _ => sum_le_sum_of_subset i

theorem split (G : SimpleGraph V) {X Y : S} (p : Disjoint X Y) (q : X ∪ Y = univ) :
    2 * G.edgeFinset.card = inc G X X + inc G Y Y + 2 * inc G X Y := by
  have h : inc G univ univ = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    unfold inc
    refine sum_congr rfl fun x _ => ?_
    simp [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, sum_boole]
  rw [← h,← q]
  have s := sym G X Y
  unfold inc at *
  simp only [sum_union p,sum_add_distrib]
  omega

theorem asCards (G : SimpleGraph V) (X Y : S) :
    inc G X Y = ∑ x ∈ X, (Y.filter (G.Adj x)).card := by simp [inc,sum_boole]

end Greedy
end SixRoots
namespace SixRoots.Greedy.Pair
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

abbrev Edge := V × V

noncomputable def E (G : SimpleGraph V) (X : S) :=
  (X ×ˢ X).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

theorem boole {α : Type} (F : Finset α) (p : α → Prop) [DecidablePred p] :
    (F.filter p).card = ∑ i ∈ F, if p i then (1:ℕ) else 0 := by
  simp only [sum_boole,Nat.cast_id]

theorem sizeE (G : SimpleGraph V) (X : S) :
    inc G X X = 2 * (E G X).card := by
  have v : (E G X).card =
      ∑ x ∈ X, ∑ y ∈ X, if x < y ∧ G.Adj x y then (1:ℕ) else 0 := by
    unfold E
    rw [boole, sum_product]
  rw [v,two_mul]
  conv_rhs => rhs; rw [sum_comm]
  unfold inc
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  by_cases a : G.Adj x y
  · rcases lt_or_gt_of_ne a.ne with h|h
    · simp [a,h,h.not_gt]
    · simp [a,a.symm,h,h.not_gt]
  · simp [a,show ¬G.Adj y x from fun e => a e.symm]

end SixRoots.Greedy.Pair
namespace SixRoots.Project
open Finset Greedy
open scoped Classical
variable (G : SimpleGraph V)
theorem losses {X Y : S} (p : Disjoint X Y) (q : X ∪ Y = univ)
    (c : V → Bool) (hx : ∀ x ∈ X, c x = false) (hy : ∀ y ∈ Y, c y = true) :
    ordered G c = inc G X X + inc G Y Y := by
  let H := part G c true
  have same (Z : S) (b : Bool) (onZ : ∀ z ∈ Z, c z = b) : inc H Z Z = inc G Z Z := by
    unfold inc
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp [H,part,onZ x hx,onZ y hy]
  have zero : inc H X Y = 0 := by
    unfold inc
    refine sum_eq_zero fun x h => sum_eq_zero fun y k => ?_
    simp [H,part,hx _ h,hy _ k]
  have e := Greedy.split H p q
  rw [same X false hx,same Y true hy,zero] at e
  have z : ordered G c = 2*H.edgeFinset.card := (conversion G c).1
  omega
theorem expand {A B : S} (d : Disjoint A B) :
    inc G (A ∪ B) (A ∪ B) = inc G A A + inc G B B + 2*inc G A B := by
  have m := sym G A B
  unfold inc at *
  simp only [sum_union d,sum_add_distrib]
  omega

end SixRoots.Project
namespace SixRoots.Side
open Finset
open scoped Classical
variable (G : SimpleGraph V)
noncomputable def nb (X : S) (x : V) : S := X.filter (G.Adj x)

end SixRoots.Side
#print axioms SixRoots.through90
#print axioms SixRoots.Greedy.Pair.sizeE
#print axioms SixRoots.Project.losses
