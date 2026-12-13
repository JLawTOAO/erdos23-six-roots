-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Adapted from @JLawTOAO, Left to Solve #201354. See NOTICE.
import HighLawrence
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Split11

/- Additional six-reference lemmas for six-reference. The accounting proof below
   generalizes Jeremy Lawrence's Split11.exactCost from #201354 to arbitrary
   colors P on the open neighborhood of x. -/

def assign (G : Graph) (x : V) (T : Bag) (P : V → Bool) (v : V) : Bool :=
  if v ∈ S G x then P v else if v = x then false else red T v

def amount (G : Graph) (x : V) (T : Bag) (P : V → Bool) :=
  inside G (R G x) T + ∑ s ∈ S G x, loss (row G (R G x) s) T (P s)

theorem assignCost (G : Graph) (x : V) (ht : G.CliqueFree 3) (T : Bag) (P : V → Bool) :
    (∑ u, ∑ v, if G.Adj u v ∧ assign G x T P u = assign G x T P v then 1 else 0)
      = 2 * amount G x T P := by
  let A := S G x
  let B := R G x
  let f := assign G x T P
  let w := mono G f
  have fx : f x = false := by simp [f, assign, inS]
  have fr (v : V) (hv : v ∈ B) : f v = red T v := by
    obtain ⟨h₁,h₂⟩ := (inR G x v).mp hv
    simp [f, assign, h₁, h₂]
  have fs (s : V) (hs : s ∈ A) : f s = P s := by
    change s ∈ S G x at hs
    simp [f, assign, hs, B]
  have wx (v : V) (hv : v ∈ B) : w x v = 0 := by
    have hh : ¬ G.Adj x v := fun h => ((inR G x v).mp hv).2 ((inS G x v).mpr h)
    simp [w, mono, hh]
  have wa (s t : V) (hs : s ∈ A) (ht' : t ∈ A) : w s t = 0 := by
    have hn := noTriangle G ht ((inS G x s).mp hs) ((inS G x t).mp ht')
    simp [w, mono, hn]
  have wr : (∑ u ∈ B, ∑ v ∈ B, w u v) = 2 * inside G B T := by
    have hr : (∑ u ∈ B, ∑ v ∈ B, w u v) = ∑ u ∈ B, ∑ v ∈ B, mono G (red T) u v := by
      apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro v hv
      simp only [w, mono, fr u hu, fr v hv]
    rw [hr]
    exact twice B _ (monoSym G _) (by intro u; simp [mono])
  have ws (s : V) (hs : s ∈ A) :
      w s x + (∑ v ∈ B, w s v) = loss (row G B s) T (P s) := by
    rw [← fs s hs]
    have adj := ((inS G x s).mp hs).symm
    simp only [w, mono, fx, adj, true_and, loss, row, sum_filter]
    congr 1
    apply sum_congr rfl
    intro v hv
    rw [fr v hv]
    by_cases e : G.Adj s v <;> simp [e, eq_comm]
  have sym (u v : V) : w u v = w v u := monoSym G f u v
  have hm : (∑ u ∈ B, ∑ s ∈ A, w u s) = ∑ s ∈ A, ∑ u ∈ B, w s u := by
    rw [sum_comm]
    exact sum_congr rfl (fun s _ => sum_congr rfl (fun u _ => sym u s))
  have w1 : (∑ v ∈ B, w x v) = 0 := sum_eq_zero wx
  have w2 : (∑ v ∈ B, w v x) = 0 := sum_eq_zero (fun v hv => (sym v x).trans (wx v hv))
  have w3 : (∑ s ∈ A, ∑ t ∈ A, w s t) = 0 :=
    sum_eq_zero (fun s hs => sum_eq_zero (fun t ht' => wa s t hs ht'))
  have w4 : (∑ s ∈ A, w x s) = ∑ s ∈ A, w s x :=
    sum_congr rfl (fun s _ => sym x s)
  have w5 : w x x = 0 := by simp [w, mono]
  have w6 : (∑ s ∈ A, w s x) + (∑ s ∈ A, ∑ v ∈ B, w s v) =
      ∑ s ∈ A, loss (row G B s) T (P s) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl ws
  change (∑ u, ∑ v, w u v) = 2 * (inside G B T + ∑ s ∈ A, loss (row G B s) T (P s))
  have spl (q : V → ℕ) : (∑ u, q u) = (∑ u ∈ B, q u) + (∑ u ∈ A, q u) + q x :=
    sep G x q
  rw [spl]
  have inn (u : V) := spl (w u)
  simp only [inn, sum_add_distrib, w1, w2, w3, w4, w5, hm, wr]
  omega

theorem failAmount {G : Graph} {x : V} (ht : G.CliqueFree 3) (bad : ¬ SixRoots.Has G 6)
    (T : Bag) (P : V → Bool) (Q : Bag) (smallQ : Q.card ≤ 6)
    (ok : SixRoots.Determines G Q (assign G x T P)) : 26 ≤ amount G x T P := by
  by_contra hlt
  apply bad
  apply SixRoots.Has.mono (k := Q.card) _ smallQ (by decide)
  refine ⟨Q,rfl,assign G x T P,?_,ok⟩
  unfold SixRoots.ordered
  rw [assignCost G x ht]
  omega

theorem failConst {G : Graph} {x : V} (ht : G.CliqueFree 3) (bad : ¬ SixRoots.Has G 6)
    (T : Bag) (smallT : T.card ≤ 1) : 26 ≤ cost G x T := by
  have smallQ : (insert x T).card ≤ 6 := by have := card_insert_le x T; omega
  have hm (J : Bag) : loss J T true = h J T := by
    rw [lossTrue,hEq]
    have := card_le_card (inter_subset_right (s₁:=J) (s₂:=T))
    omega
  have hb : 26 ≤ amount G x T (fun _ => true) := by
    apply failAmount ht bad T _ (insert x T) smallQ
    intro u hu v hv he
    obtain ⟨u₁,u₂⟩ := not_or.mp (mt mem_insert.mpr hu)
    obtain ⟨v₁,v₂⟩ := not_or.mp (mt mem_insert.mpr hv)
    have H : u ∈ S G x ↔ v ∈ S G x := by
      rw [inS,inS,G.adj_comm x u,G.adj_comm x v]
      exact he x (mem_insert_self ..)
    simp [assign,H,u₁,v₁,red,u₂,v₂]
  simpa only [amount,cost,hm] using hb

theorem failExterior {G : Graph} {x : V} (ht : G.CliqueFree 3)
    (bad : ¬ SixRoots.Has G 6) :
    26 ≤ edges G (R G x) ∧
    ∀ b ∈ R G x, 26 + d G (R G x) b ≤ edges G (R G x) + d G (S G x) b := by
  constructor
  · rw [← atEmpty]
    exact failConst ht bad _ (by simp)
  intro b hb
  rw [← atSingle G x b hb]
  exact Nat.add_le_add_right (failConst ht bad _ (by simp)) _

end Split11
end
#print axioms Split11.assignCost
#print axioms Split11.failAmount
#print axioms Split11.failConst
#print axioms Split11.failExterior
