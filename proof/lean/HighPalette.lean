-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Adapted from @JLawTOAO, Left to Solve #201354. See NOTICE.
import HighChoice
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Split11

/- In an exterior row trial, either b and at most five exceptional true
   vertices suffice, or x, b and four of the false vertices suffice to
   recover a proportion of the unrestricted saving. -/

def extra (G : Graph) (x b : V) : Bag :=
  S G x \ (flips G x (row G (R G x) b) ∪ row G (S G x) b)

theorem cannotFlip {G : Graph} {x b : V} (ht : G.CliqueFree 3) :
    Disjoint (flips G x (row G (R G x) b)) (row G (S G x) b) := by
  apply disjoint_left.mpr
  intro u hd hr
  have ht' : row G (R G x) u ∩ row G (R G x) b = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hv₁,hv₂⟩ := mem_inter.mp hv
    exact noTriangle G ht (mem_filter.mp hr).2 (mem_filter.mp hv₂).2
      (mem_filter.mp hv₁).2
  have bad := (mem_filter.mp hd).2
  rw [lossTrue,ht',card_empty] at bad
  omega

theorem extraSize {G : Graph} {x b : V} (ht : G.CliqueFree 3) :
    (flips G x (row G (R G x) b)).card + d G (S G x) b + (extra G x b).card =
      (S G x).card := by
  have sub : flips G x (row G (R G x) b) ∪ row G (S G x) b ⊆ S G x :=
    union_subset (filter_subset _ _) (rowSub ..)
  unfold extra d
  rw [← card_union_of_disjoint (cannotFlip ht),card_sdiff_of_subset sub]
  have := card_le_card sub
  omega

theorem offBase {G : Graph} {x b : V} (hb : b ∈ R G x) (F : Bag)
    {v : V} (hv : v ∉ S G x) :
    assign G x (row G (R G x) b) (keep F) v = decide (G.Adj v b) := by
  by_cases he : v=x
  · subst v
    have hn : ¬ G.Adj x b := mt (inS G x b).mpr ((inR G x b).mp hb).2
    simp [assign,hv,hn]
  · have hR := (inR G x v).mpr ⟨he,hv⟩
    simp [assign,hv,he,red,row,hR,G.adj_comm b v]

theorem byExtras {G : Graph} {x b : V} (ht : G.CliqueFree 3) (hb : b ∈ R G x) :
    SixRoots.Determines G (insert b (extra G x b))
      (assign G x (row G (R G x) b) (keep (flips G x (row G (R G x) b)))) := by
  let D := flips G x (row G (R G x) b)
  have recipe (v : V) (hv : v ∉ insert b (extra G x b)) :
      assign G x (row G (R G x) b) (keep D) v = decide (G.Adj v b) := by
    by_cases insideA : v ∈ S G x
    · have hm : v ∉ D ↔ G.Adj v b := by
        constructor
        · intro h
          by_contra hn
          exact hv (mem_insert_of_mem (mem_sdiff.mpr ⟨insideA,fun a =>
            (mem_union.mp a).elim h (fun r => hn (mem_filter.mp r).2.symm)⟩))
        · intro e hd
          exact disjoint_left.mp (cannotFlip (x:=x) (b:=b) ht) hd
            (mem_filter.mpr ⟨insideA,e.symm⟩)
      simp [assign,insideA,keep,hm]
    exact offBase hb D insideA
  intro u hu v hv he
  change assign G x _ (keep D) u = assign G x _ (keep D) v
  rw [recipe u hu,recipe v hv]
  simp [he b (mem_insert_self ..)]

theorem byExceptions {G : Graph} {x b : V} (hb : b ∈ R G x) (F : Bag) :
    SixRoots.Determines G (insert x (insert b F)) (assign G x (row G (R G x) b) (keep F)) := by
  intro u hu v hv he
  have eq : u ∈ S G x ↔ v ∈ S G x := by
    rw [inS,inS,G.adj_comm x u,G.adj_comm x v]
    exact he x (mem_insert_self ..)
  by_cases insideA : u ∈ S G x
  · have h₁ : u ∉ F := fun t => hu (mem_insert_of_mem (mem_insert_of_mem t))
    have h₂ : v ∉ F := fun t => hv (mem_insert_of_mem (mem_insert_of_mem t))
    simp [assign,insideA,eq.mp insideA,keep,h₁,h₂]
  rw [offBase hb F insideA,offBase hb F (mt eq.mpr insideA)]
  simp [he b (mem_insert_of_mem (mem_insert_self ..))]

def adjusted (G : Graph) (x : V) (J : Bag) (b : V) :=
  6 * h J (row G (R G x) b) + surcharge (S G x).card (d G (S G x) b) * diff J (row G (R G x) b)

theorem failPalette {G : Graph} {x : V} (ht : G.CliqueFree 3) (bad : ¬ SixRoots.Has G 6)
    (size : (S G x).card=12 ∨ (S G x).card=13) (b : V) (hb : b ∈ R G x) :
    6*(26 + vol G (R G x) (row G (R G x) b)) ≤
      6*edges G (R G x) + ∑ i ∈ S G x, adjusted G x (row G (R G x) i) b := by
  let A := S G x
  let B := R G x
  let T := row G B b
  let D := flips G x T
  let w := fun i => diff (row G B i) T
  let r := surcharge A.card (d G A b)
  have sel : ∃ F ⊆ D, 26 ≤ amount G x T (keep F) ∧
      6 * ∑ i ∈ D, w i ≤ 6 * ∑ i ∈ F, w i + r * ∑ i ∈ D, w i := by
    by_cases good : (extra G x b).card ≤ 5
    · have hc : (insert b (extra G x b)).card ≤ 6 := by
        have := card_insert_le b (extra G x b)
        omega
      exact ⟨D,Subset.rfl,failAmount ht bad _ _ _ hc (byExtras ht hb),by omega⟩
    have h := extraSize (x:=x) (b:=b) ht
    obtain ⟨F,sF,cF,pF⟩ := selection (D:=D) (a₀:=d G A b) w size (by
      change D.card + d G A b + (extra G x b).card = A.card at h
      change D.card + d G A b + 6 ≤ A.card
      omega)
    have hc : (insert x (insert b F)).card ≤ 6 := by
      have := card_insert_le x (insert b F)
      have := card_insert_le b F
      omega
    exact ⟨F,sF,failAmount ht bad _ _ _ hc (byExceptions hb F),pF⟩
  obtain ⟨F,hf,fails,credit⟩ := sel
  have id := amountKeep G x T F hf
  have bi := independentCut G B T (rowSub ..) (indRow G ht _ _)
  change amount G x T (keep F) + ∑ i ∈ F, w i =
      inside G B T + ∑ i ∈ A, h (row G B i) T + ∑ i ∈ D, w i at id
  have move : ∑ i ∈ D, w i = ∑ i ∈ A, w i := flipsSum G x T
  change 6*(26 + vol G B T) ≤
    6*edges G B + ∑ i ∈ A, (6*h (row G B i) T + r*w i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← move]
  omega

end Split11
end
#print axioms Split11.cannotFlip
#print axioms Split11.extraSize
#print axioms Split11.offBase
#print axioms Split11.byExtras
#print axioms Split11.byExceptions
#print axioms Split11.failPalette
