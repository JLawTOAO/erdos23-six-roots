-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeRich
/-!
Crossing cap six on the smaller balanced side when that side has at most
ten internal edges. A putative active seven has a neighbor of crossing
degree five, and the two stars give an inexpensive anchor.
-/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y U : S} {k : ℕ}

theorem sum_extra (G : Graph) {m : ℕ} (s : U ⊆ X)
    (cap : ∀ x ∈ X, d G Y x ≤ m+1) :
    inc G U Y ≤ U.card*m + (U.filter fun x => d G Y x = m+1).card := by
  have top (x : V) (h : x ∈ U) :
      d G Y x ≤ m + (if d G Y x = m+1 then 1 else 0) := by
    have a := cap x (s h)
    split <;> omega
  have v := sum_le_sum top
  rw [sum_d,sum_add_distrib,sum_const,smul_eq_mul,sum_boole,Nat.cast_id] at v
  exact v

theorem Case.richEnd (f : Case G X Y k) {i j : V}
    (hi : i ∈ X) (hj : j ∈ X) (e : G.Adj i j)
    (width : 14 ≤ d G univ i + d G univ j)
    (wide : Y.card ≤ d G Y i + d G Y j + 1)
    {m n : ℕ} (cap : ∀ x ∈ X, d G Y x ≤ m+1) (top : d G Y i = m+1)
    (high : (X.filter fun x => d G Y x = m+1).card ≤ n+1)
    (cheap : 2*((X.card - (d G X i + d G X j))*m + n) + inc G X X ≤ 94) :
    Has G 6 := by
  let T := nb G X i ∪ nb G X j
  let H := X.filter fun x => d G Y x = m+1
  have w : i ∈ H := mem_filter.mpr ⟨hi,top⟩
  have s : T ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
  have z : (X \ T).filter (fun x => d G Y x = m+1) ⊆ H.erase i := by
    intro a h
    obtain ⟨u,v⟩ := mem_filter.mp h
    obtain ⟨x,y⟩ := mem_sdiff.mp u
    have no : a ≠ i := by
      intro eq
      subst a
      exact y (mem_union_right _ (mem_filter.mpr ⟨hi,e.symm⟩))
    exact mem_erase.mpr ⟨no,mem_filter.mpr ⟨x,v⟩⟩
  have c := card_le_card z
  rw [card_erase_of_mem w] at c
  have u := sum_extra G (U:=X \ T) sdiff_subset cap
  rw [card_sdiff_of_subset s,show T.card = d G X i + d G X j from
    card_union_of_disjoint (f.nodup e)] at u
  change H.card ≤ n+1 at high
  apply f.richAnchor hi hj e width wide
  change 2 * inc G (X \ T) Y + inc G X X ≤ 94
  omega

theorem Case.noPureSeven2 (f : Case G X Y 2) (bad : ¬ Has G 6)
    (beta : Seven.beta G = 23) (sx : X.card = 12) (sy : Y.card = 13)
    (many : 25 ≤ inc G Y Y) {i : V} (hi : i ∈ X) (pure : d G X i = 0) :
    d G Y i ≤ 6 := by
  by_contra! big
  have t := f.seven2 sy hi
  have r : Ready G X Y i := by
    refine ⟨by omega,fun x hx => ?_⟩
    have z : 0 < d G X i := card_pos.mpr ⟨x,hx⟩
    omega
  obtain ⟨L,s,n,u,w⟩ := f.boundary hi r
  have cap (x : V) (h : x ∈ L) : d G Y x ≤ 2 := by
    have a := f.turn.ct2 sx (s h)
    have b := f.rev.dg (s h)
    have c := w x h
    by_contra! large
    have all : ∀ z ∈ nb G Y x, gap G Y X z = 0 := by
      intro z hz
      obtain ⟨j,e⟩ := mem_filter.mp hz
      have v := f.rev.smallProduct (s h) j e (by omega)
      omega
    have q := f.turn.tight2 bad beta (filter_subset _ _) (f.rev.ind x) all
    change d G Y x + 12 ≤ Y.card at q
    omega
  have p := outsideFree G s u
  have a := sum_cap G cap
  omega

theorem Case.activeSeven2 (f : Case G X Y 2) (bad : ¬ Has G 6)
    (beta : Seven.beta G = 23) (sx : X.card = 12) (sy : Y.card = 13)
    (many : 25 ≤ inc G Y Y) {i : V} (hi : i ∈ X) (c : d G Y i = 7) :
    d G X i = 4 := by
  have pos : 0 < d G X i := Nat.pos_of_ne_zero fun e =>
    (not_le_of_gt (show 6 < d G Y i by omega)) (f.noPureSeven2 bad beta sx sy many hi e)
  obtain ⟨j,h⟩ := card_pos.mp pos
  obtain ⟨a,b⟩ := mem_filter.mp h
  have u := f.strict2 bad beta sx a
  have z := f.cap11 i
  have w := f.dg hi
  by_contra! ne
  have v := f.smallProduct hi a b (by omega)
  omega

theorem Case.lightSix2 (f : Case G X Y 2) (bad : ¬ Has G 6)
    (beta : Seven.beta G = 23) (sx : X.card = 12) (sy : Y.card = 13)
    (few : inc G X X ≤ 20) {i : V} (hi : i ∈ X) : d G Y i ≤ 6 := by
  have many : 25 ≤ inc G Y Y := by have := f.opt; omega
  let H := X.filter fun x => d G Y x = 7
  have s : H ⊆ X := filter_subset _ _
  have hi4 (x : V) (a : x ∈ H) : d G X x = 4 :=
    f.activeSeven2 bad beta sx sy many (s a) (mem_filter.mp a).2
  have ind : Free G H := by
    intro x a y b e
    have t := f.cap19 e
    rw [hi4 x a,hi4 y b,(mem_filter.mp a).2,(mem_filter.mp b).2] at t
    omega
  have small : H.card ≤ 2 := by
    have a := insideFree G s ind
    have v := sum_floor G (m:=4) fun x a => (hi4 x a).ge
    omega
  by_contra! high
  have top := f.seven2 sy hi
  have c : d G Y i = 7 := by omega
  have d4 := hi4 i (mem_filter.mpr ⟨hi,c⟩)
  have z := f.dg hi
  obtain ⟨j,v,w⟩ : ∃ j ∈ nb G X i, 5 ≤ d G Y j := by
    by_contra! no
    let U := nb G X i
    have su : U ⊆ X := filter_subset _ _
    have low := sum_cap G (m:=4) (X:=U) (Y:=Y) fun _ h => Nat.le_of_lt_succ (no _ h)
    have rest := sum_extra G (m:=6) (U:=X \ U) sdiff_subset (fun _ h => f.seven2 sy h)
    have n := card_le_card (show (X \ U).filter (fun x => d G Y x = 6+1) ⊆ H from
      filter_subset_filter _ sdiff_subset)
    rw [card_sdiff_of_subset su] at rest
    have total := f.high
    rw [pieces G Y su] at total
    have eq : U.card = 4 := d4
    omega
  obtain ⟨hj,e⟩ := mem_filter.mp v
  have u := f.adjacent hi hj e
  have a := f.dg hj
  apply bad
  refine f.richEnd hi hj e ?_ (by omega) (m:=6) (n:=1) (fun _ h => f.seven2 sy h) c small ?_
  · rw [f.total i,f.total j]
    omega
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.sum_extra
#print axioms SixRoots.Pivot.Case.richEnd
#print axioms SixRoots.Pivot.Case.noPureSeven2
#print axioms SixRoots.Pivot.Case.activeSeven2
#print axioms SixRoots.Pivot.Case.lightSix2
