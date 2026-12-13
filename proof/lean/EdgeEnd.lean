-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeLinks
import TopThree
/-!
The final two centers. Adjacent centers tax only pairs from disjoint
stars. For independent centers, a gap-two center forces every other
center to have crossing degree six. The sharpened pair inequality
strictly covers the borderline where the looser estimate gave equality.
-/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y C : S}

noncomputable def mark (G : Graph) (x z : V) : ℕ := if G.Adj x z then 1 else 0

theorem countMarks (G : Graph) (x : V) (P : S) : (∑ z ∈ P, mark G x z) = d G P x := by
  simp [mark,d,nb,sum_boole]

theorem LightCut.noLinked (f : LightCut G X Y C) (n : C.card = 2)
    {x y : V} (a : x ∈ C) (b : y ∈ C) (e : G.Adj x y) : False := by
  let P := X \ C
  have tax (i : V) (_ : i ∈ P) (j : V) (_ : j ∈ P)
      (w : nb G X i ∪ nb G X j = C) :
      1 ≤ mark G x i * mark G y j + mark G x j * mark G y i := by
    have u := mem_union.mp (show x ∈ nb G X i ∪ nb G X j from w.symm ▸ a)
    have v := mem_union.mp (show y ∈ nb G X i ∪ nb G X j from w.symm ▸ b)
    rcases u with r|r <;> rcases v with s|s
    · exact (f.ind i x r y s e).elim
    · simp [mark,(mem_filter.mp r).2.symm,(mem_filter.mp s).2.symm]
    · simp [mark,(mem_filter.mp r).2.symm,(mem_filter.mp s).2.symm]
    · exact (f.ind j x r y s e).elim
  have t := f.links n (mark G x) (mark G y) tax
  rw [countMarks,countMarks] at t
  have all : ({x,y} : S) = C := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,a,b]) (by rw [card_pair e.ne,n])
  have m : d G P x + d G P y = inc G C P := by
    rw [← edge_pair_inc G P e.ne,all]
  have r := pieces G X f.sub
  have q := pieces G C f.sub
  rw [sym G X C,sym G (X \ C) C] at q
  have g : inc G C P ≤ inc G P X := by
    rw [sym]
    exact Greedy.mono (Subset.refl _) f.sub
  have u := f.cheap
  change inc G X X = inc G C X + inc G P X at r
  change inc G C X = inc G C C + inc G C P at q
  have lim : d G P x + d G P y ≤ 7 := by omega
  have prod : 2*d G P x*d G P y ≤ 24 := by
    have l : d G P x ≤ 7 := by omega
    interval_cases (d G P x) <;> omega
  have l := f.surplus (show P ⊆ X from sdiff_subset)
  have np : P.card = 10 := by rw [show P = X \ C from rfl,card_sdiff_of_subset f.sub,f.sx,n]
  change 9 * inc G P Y ≤ 468 + 2 * d G P x * d G P y at t
  omega

theorem LightCut.paid (f : LightCut G X Y C) (free : Free G C)
    {x y : V} (a : x ∈ C) (b : y ∈ C) (ne : x ≠ y)
    (two : gap G X Y x = 2) : d G Y y = 6 := by
  let H := nb G X x
  have u : H ⊆ X \ C := by
    intro z h
    obtain ⟨p,q⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨p,fun hx => free x a z hx q⟩
  have low := sum_cap G (X:=H) (m:=5) fun z h => f.pays a two (u h) (mem_filter.mp h).2
  have p : Disjoint ({x,y} : S) H := by
    apply disjoint_left.mpr
    intro z hz h
    have r : ({x,y} : S) ⊆ C := by simp [insert_subset_iff,a,b]
    exact (mem_sdiff.mp (u h)).2 (r hz)
  have s : ({x,y} : S) ∪ H ⊆ X := union_subset
    (Subset.trans (show ({x,y} : S) ⊆ C from by simp [insert_subset_iff,a,b]) f.sub) (filter_subset _ _)
  have k := f.surplus s
  rw [card_union_of_disjoint p,card_pair ne,← sum_d,sum_union p,sum_pair ne,sum_d] at k
  have eq : H.card + 2 = d G Y x := by
    have r := f.dg (f.sub a)
    rw [two] at r
    exact r
  have z := f.six y (f.sub b)
  omega

theorem LightCut.noTwo (f : LightCut G X Y C) (n : C.card = 2)
    (free : Free G C) {x : V} (a : x ∈ C) (two : gap G X Y x = 2) : False := by
  obtain ⟨y,b,ne⟩ : ∃ y ∈ C, x ≠ y := by
    by_contra! no
    have s : C ⊆ {x} := fun _ h => mem_singleton.mpr (no _ h).symm
    have w := card_le_card s
    rw [card_singleton] at w
    omega
  have all : ({x,y} : S) = C := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,a,b]) (by rw [card_pair ne,n])
  have six := f.paid free a b ne two
  have small := insideFree G f.sub free
  have m : d G X x + d G X y = inc G C X := by
    rw [← edge_pair_inc G X ne,all]
  have l := f.cheap
  have dx := f.dg (f.sub a)
  have dy := f.dg (f.sub b)
  have py := f.pos y (f.sub b)
  have gy : gap G X Y y = 1 := by
    have cap := ((f.center y).mp b).2
    by_contra! no
    have u := f.paid free b a ne.symm (by omega)
    omega
  have t : d G (X \ C) x ≤ 2 := by
    have h : d G (X \ C) x ≤ d G X x := card_le_card (filter_subset_filter _ sdiff_subset)
    omega
  have tax (i : V) (_ : i ∈ X \ C) (j : V) (_ : j ∈ X \ C)
      (w : nb G X i ∪ nb G X j = C) :
      1 ≤ mark G x i * 1 + mark G x j * 1 := by
    have u := mem_union.mp (show x ∈ nb G X i ∪ nb G X j from w.symm ▸ a)
    rcases u with h|h <;> simp [mark,(mem_filter.mp h).2.symm]
  have v := f.links n (mark G x) (fun _ => 1) tax
  rw [countMarks,sum_const,smul_eq_mul,card_sdiff_of_subset f.sub,f.sx,n] at v
  have e := f.high
  rw [pieces G Y f.sub,← all,edge_pair_inc G Y ne,all] at e
  omega

theorem LightCut.impossible (f : LightCut G X Y C) : False := by
  have small := f.two
  have two : C.card = 2 := by
    by_contra! ne
    have h : C.card ≤ 1 := by omega
    have free : Free G C := fun x hx y hy e => e.ne (card_le_one.mp h x hx y hy)
    have u := sum_le_sum (s:=C) fun z hz => ((f.center z).mp hz).2
    rw [sum_const,smul_eq_mul] at u
    exact f.noFree free (by omega)
  have free : Free G C := fun _ a _ b e => f.noLinked two a b e
  have all (x : V) (h : x ∈ C) : gap G X Y x ≤ 1 := by
    have u := ((f.center x).mp h).2
    by_contra! n
    exact f.noTwo two free h (by omega)
  have q := sum_le_sum all
  rw [sum_const,smul_eq_mul,two] at q
  exact f.noFree free q

theorem Case.light2 (f : Case G X Y 2) (bad : ¬ Has G 6) (beta : Seven.beta G = 23)
    (sx : X.card = 12) (sy : Y.card = 13) (few : inc G X X ≤ 14) : False := by
  have cap (i : V) (hi : i ∈ X) : d G Y i ≤ 6 := f.lightSix2 bad beta sx sy (by omega) hi
  let C := X.filter (fun i => gap G X Y i ≤ 2)
  have outer : Free G (X \ C) := by
    intro i a j b e
    obtain ⟨hi,v⟩ := mem_sdiff.mp a
    obtain ⟨hj,w⟩ := mem_sdiff.mp b
    have u : 2 < gap G X Y i := lt_of_not_ge fun g => v (mem_filter.mpr ⟨hi,g⟩)
    have z : 2 < gap G X Y j := lt_of_not_ge fun g => w (mem_filter.mpr ⟨hj,g⟩)
    have p := f.adjacent hi hj e
    exact f.noTriple2 sx sy cap few hi hj e (by omega) (by omega)
  exact LightCut.impossible (C:=C) ⟨f,sx,sy,few,cap,
    fun _ h => f.strict2 bad beta sx h,fun _ => mem_filter,outer⟩

theorem Case.unready2 (f : Case G X Y 2) (bad : ¬ Has G 6) (beta : Seven.beta G = 23)
    (sx : X.card = 12) (sy : Y.card = 13) (nr : ¬∃ i ∈ Y, Ready G Y X i) : False := by
  have a := f.turn.unreadyMany2 bad sy sx nr
  have b := f.opt
  have p := Pair.sizeE G X
  exact f.light2 bad beta sx sy (by omega)

end SixRoots.Pivot
#print axioms SixRoots.Pivot.countMarks
#print axioms SixRoots.Pivot.LightCut.noLinked
#print axioms SixRoots.Pivot.LightCut.paid
#print axioms SixRoots.Pivot.LightCut.noTwo
#print axioms SixRoots.Pivot.LightCut.impossible
#print axioms SixRoots.Pivot.Case.light2
#print axioms SixRoots.Pivot.Case.unready2
