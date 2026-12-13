-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Forest
import EdgePair
namespace SixRoots.Pivot
open Finset Greedy Project Side
open scoped Classical
variable {G : Graph}

theorem hard_of_bad (bad : ¬ Has G 6) {k : ℕ} (bound : Seven.beta G + k ≤ 25) :
    Hard G k := by
  intro R n c v
  by_contra! w
  exact bad ((show Has G R.card from ⟨R,rfl,c,by omega,v⟩).mono n (by decide))

theorem split_best (G : Graph) :
    ∃ X Y : S, Disjoint X Y ∧ X ∪ Y = univ ∧ inc G X X + inc G Y Y = 2*Seven.beta G := by
  have hmem : Seven.beta G ∈ univ.image (Seven.loss G) := min'_mem _ _
  obtain ⟨c,_,hc⟩ := mem_image.mp hmem
  let X : S := univ.filter (fun i => c i = false)
  let Y : S := univ.filter (fun i => c i = true)
  have p : Disjoint X Y := disjoint_left.mpr fun i hi hj =>
    Bool.false_ne_true ((show c i = false from (mem_filter.mp hi).2).symm.trans (mem_filter.mp hj).2)
  have q : X ∪ Y = univ := by
    ext i
    cases e : c i <;> simp [X,Y,e]
  refine ⟨X,Y,p,q,?_⟩
  rw [← losses G p q c (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2),
    exact_loss,hc]

theorem extractCase (tf : G.CliqueFree 3) (bad : ¬ Has G 6)
    (small : ∀ i, d G univ i ≤ 11) {k : ℕ} (bound : Seven.beta G + k ≤ 25) :
    ∃ X Y : S, Case G X Y k := by
  have many : 91 ≤ G.edgeFinset.card :=
    Nat.lt_of_not_ge fun low => bad (through90 G tf low)
  obtain ⟨X,Y,p,q,loss⟩ := split_best G
  have caps : Caps G := ⟨small,fun i j e => by by_contra! n; exact bad (edge_has tf small e n)⟩
  have f : Frame G X Y k := ⟨tf,hard_of_bad bad bound,p,q,loss⟩
  have h := f.cross
  exact ⟨X,Y,f,caps,many,by omega,bound⟩

theorem bounded21 (G : Graph) (tf : G.CliqueFree 3)
    (small : ∀ i, d G univ i ≤ 11) (low : Seven.beta G ≤ 21) : Has G 6 := by
  by_contra bad
  obtain ⟨_,_,f⟩ := extractCase tf bad small (k:=4) (by omega)
  exact f.four_false

theorem budget21 (G : Graph) (tf : G.CliqueFree 3)
    (small : ∀ i, d G univ i ≤ 11)
    (low : ∃ c : V → Bool, ordered G c ≤ 42) : Has G 6 := by
  obtain ⟨c,h⟩ := low
  rw [exact_loss] at h
  have b := Seven.beta_le G c
  exact bounded21 G tf small (by omega)
end SixRoots.Pivot
#print axioms SixRoots.Pivot.hard_of_bad
#print axioms SixRoots.Pivot.split_best
#print axioms SixRoots.Pivot.extractCase
#print axioms SixRoots.Pivot.bounded21
#print axioms SixRoots.Pivot.budget21
