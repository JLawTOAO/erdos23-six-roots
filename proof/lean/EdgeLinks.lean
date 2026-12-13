-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeSites
/-!
For a pair of centers, charge one extra correction only to pairs of
noncenters that see both. Use the sharper inequality x² + 6(x+z) ≤
10x + 12 for x+z ≤ 6 and z ≤ 2.
-/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y C P : S}

theorem LightCut.noFree (f : LightCut G X Y C) (ind : Free G C)
    (allow : (∑ z ∈ C, gap G X Y z) ≤ 2) : False := by
  let P := X \ C
  have s : P ⊆ X := sdiff_subset
  have bound (i : V) (hi : i ∈ P) (j : V) (hj : j ∈ P) (_ : i ≠ j) :
      (nb G Y i ∪ nb G Y j).card ≤ 8 := by
    have v := f.unionBound ind allow (s hi) (s hj) (f.touch hi) (f.touch hj)
    rw [f.sy] at v
    omega
  have t := f.support0 f.sy s bound
  have low := f.surplus s
  have n : P.card = 12 - C.card := by
    rw [show P = X \ C from rfl,card_sdiff_of_subset f.sub,f.sx]
  have c := f.two
  have a : 10 ≤ P.card := by omega
  have b : P.card ≤ 12 := by omega
  interval_cases P.card <;> omega

theorem LightCut.pairTax (f : LightCut G X Y C) (n : C.card = 2)
    {i j : V} (hi : i ∈ X \ C) (hj : j ∈ X \ C)
    {m : ℕ} (fee : nb G X i ∪ nb G X j = C → 1 ≤ m) :
    (nb G Y i ∪ nb G Y j).card ≤ 8 + m := by
  let H := nb G X i ∪ nb G X j
  have s : H ⊆ C := union_subset (f.touch hi) (f.touch hj)
  have limit : H.card ≤ m + 1 := by
    have a := card_le_card s
    by_cases u : C.card ≤ H.card
    · have t := fee (eq_of_subset_of_card_le s u)
      omega
    omega
  have x := (mem_sdiff.mp hi).1
  have y := (mem_sdiff.mp hj).1
  by_cases e : H.Nonempty
  · obtain ⟨w,hw⟩ := e
    have l : ({w} : S) ⊆ H := singleton_subset_iff.mpr hw
    have cheap : (∑ z ∈ ({w} : S), gap G X Y z) ≤ 2 := by
      rw [sum_singleton]
      exact ((f.center w).mp (s hw)).2
    have t := f.fixX (show ({i,j} : S) ⊆ X by simp [insert_subset_iff,x,y])
      (SixRoots.Pivot.two G X i j) (SixRoots.Pivot.two G Y i j) (l.trans (s.trans f.sub)) (by simp [Free]) cheap l
    let R := nb G Y i ∪ nb G Y j
    have r : R ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
    have a := card_union_le ({i,j} : S) (H \ {w})
    have b := card_union_le (({i,j} : S) ∪ (H \ {w})) (Y \ R)
    have c := card_insert_le i ({j} : S)
    rw [card_singleton] at c
    rw [card_sdiff_of_subset l,card_singleton] at a
    rw [card_sdiff_of_subset r,f.sy] at b
    have u := card_le_card r
    rw [f.sy] at u
    change 7 ≤ (({i,j} : S) ∪ (H \ {w}) ∪ (Y \ R)).card at t
    change R.card ≤ 8 + m
    omega
  · have eq := not_nonempty_iff_eq_empty.mp e
    have t := f.unionBound (L:=H) (by rw [eq]; simp [Free]) (by rw [eq]; simp)
      x y subset_union_left subset_union_right
    rw [f.sy] at t
    omega

theorem link_sum (P : S) (a b : V → ℕ) :
    (∑ i ∈ P, ∑ j ∈ P.erase i, (a i * b j + a j * b i)) ≤
      2 * (∑ i ∈ P, a i) * (∑ i ∈ P, b i) := by
  calc
    _ ≤ ∑ i ∈ P, ∑ j ∈ P, (a i * b j + a j * b i) := by
      exact sum_le_sum fun i _ => sum_le_sum_of_subset (erase_subset _ _)
    _ = _ := by
      simp_rw [sum_add_distrib,← mul_sum,← sum_mul]
      rw [← mul_sum]
      ring

theorem LightCut.links (f : LightCut G X Y C) (n : C.card = 2) (a b : V → ℕ)
    (fee : ∀ i ∈ X \ C, ∀ j ∈ X \ C, nb G X i ∪ nb G X j = C →
      1 ≤ a i * b j + a j * b i) :
    9*inc G (X \ C) Y ≤ 468 + 2*(∑ i ∈ X \ C, a i)*(∑ j ∈ X \ C, b j) := by
  let P := X \ C
  have s : P ⊆ X := sdiff_subset
  have np : P.card = 10 := by rw [show P = X \ C from rfl,card_sdiff_of_subset f.sub,f.sx,n]
  have t := jointSum G Y P (fun i j => a i * b j + a j * b i)
    (fun i hi j hj _ => f.pairTax n hi hj (fee i hi j hj))
  have bound (y : V) (hy : y ∈ Y) :
      d G P y * d G P y + 6*d G X y ≤ 10*d G P y + 12 := by
    have c := f.turn.ct2 f.sx hy
    have v : d G C y ≤ 2 := n ▸ card_le_card (filter_subset (G.Adj y) C)
    have m : d G P y + d G C y = d G X y := minus G y f.sub
    have z : d G P y ≤ 6 := by omega
    interval_cases (d G P y) <;> omega
  have q := sum_le_sum bound
  rw [sum_add_distrib,← mul_sum,sum_d,sym G Y X,sum_add_distrib,← mul_sum,sum_d,
    sym G Y P,sum_const,smul_eq_mul,f.sy] at q
  have v := f.high
  have m := link_sum P a b
  rw [np] at t
  change 9*inc G P Y ≤ 468 + 2*(∑ i ∈ P, a i)*(∑ j ∈ P, b j)
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.LightCut.noFree
#print axioms SixRoots.Pivot.LightCut.pairTax
#print axioms SixRoots.Pivot.link_sum
#print axioms SixRoots.Pivot.LightCut.links
