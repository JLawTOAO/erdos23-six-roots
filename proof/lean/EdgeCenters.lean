-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeLight
import Forest
/-!
Balanced split with no ready vertex on the larger side. A gap-two
vertex must see a crossing-six neighbor. Its gap is forced to one.
Consequently all internal edges touch a single possible center.
-/
namespace SixRoots.Pivot
open Finset Greedy Project Side
open scoped Classical
variable {G : Graph} {X Y : S}

theorem Case.neighborSix3 (f : Case G X Y 3) (sx : X.card = 12)
    (cap : ∀ x ∈ X, d G Y x ≤ 6) {i : V} (hi : i ∈ X) (two : gap G X Y i = 2) :
    ∃ j ∈ nb G X i, d G Y j = 6 := by
  by_contra! no
  have sub : nb G X i ⊆ X := filter_subset _ _
  have small (x : V) (hx : x ∈ nb G X i) : d G Y x ≤ 5 := by
    have l := cap x (sub hx)
    have w := no x hx
    omega
  have a := sum_cap G small
  have b := f.surplus3 sx cap (insert_subset hi sub)
  have n : i ∉ nb G X i := fun u => G.loopless.irrefl _ (mem_filter.mp u).2
  rw [card_insert_of_notMem n,← sum_d,sum_insert n,sum_d] at b
  have z := f.dg hi
  have eq : (nb G X i).card = d G X i := rfl
  rw [eq] at a b
  omega

theorem Case.sixSmall3 (f : Case G X Y 3) (sx : X.card = 12) (sy : Y.card = 13)
    (cap : ∀ x ∈ X, d G Y x ≤ 6) (few : inc G X X ≤ 11)
    {i j : V} (hi : i ∈ X) (two : gap G X Y i = 2)
    (hj : j ∈ X) (e : G.Adj i j) (six : d G Y j = 6) : gap G X Y j ≤ 2 := by
  by_contra! high
  have three : gap G X Y j = 3 := by
    by_contra! ne
    have x := f.smallProduct hj hi e.symm (by omega)
    omega
  let H := nb G X j
  have sub : H ⊆ X := filter_subset _ _
  have n : H.card = 3 := by
    change d G X j = 3
    have x := f.dg hj
    omega
  have t (x : V) (a : x ∈ H) : d G Y x ≤ d G X x + 2 := by
    obtain ⟨u,v⟩ := mem_filter.mp a
    have b := f.dg u
    by_contra! big
    have z := f.lowPair3 sy hj u v high (by omega)
    omega
  have a := sum_le_sum t
  rw [sum_d,sum_add_distrib,sum_d,sum_const,smul_eq_mul,n] at a
  have b := f.surplus3 sx cap sub
  have c := insideFree G sub (f.ind j)
  omega

theorem Case.center3 (f : Case G X Y 3) (sx : X.card = 12) (sy : Y.card = 13)
    (cap : ∀ x ∈ X, d G Y x ≤ 6) (few : inc G X X ≤ 11)
    {i j : V} (hi : i ∈ X) (two : gap G X Y i = 2)
    (hj : j ∈ X) (e : G.Adj i j) : gap G X Y j = 1 := by
  obtain ⟨z,h,six⟩ := f.neighborSix3 sx cap hi two
  obtain ⟨u,v⟩ := mem_filter.mp h
  have b := f.sixSmall3 sx sy cap few hi two u v six
  have l := f.dg u
  have a := f.strict3 sx u
  have one : gap G X Y z = 1 := by
    by_contra! no
    have r : gap G X Y z = 2 := by omega
    obtain ⟨w,t,c⟩ := f.neighborSix3 sx cap u r
    obtain ⟨y,g⟩ := mem_filter.mp t
    have s := f.sixSmall3 sx sy cap few u r y g c
    have p := lightPair few u y g.ne
    have q := f.dg y
    omega
  have p := lightPair few hi u v.ne
  have eq : j = z := by
    have size : (nb G X i).card ≤ 1 := by
      change d G X i ≤ 1
      omega
    exact card_le_one.mp size j (mem_filter.mpr ⟨hj,e⟩) z h
  exact eq.symm ▸ one

theorem Case.unready3 (f : Case G X Y 3) (sx : X.card = 12) (sy : Y.card = 13)
    (nr : ¬∃ i ∈ Y, Ready G Y X i) : False := by
  have many := f.turn.unreadyMany3 sy sx nr
  have few : inc G X X ≤ 11 := by
    have a := f.opt
    have b := f.loss
    omega
  have cap (x : V) (h : x ∈ X) : d G Y x ≤ 6 := f.lightCap3 sx sy many h
  let C := X.filter fun x => gap G X Y x = 1
  have s : C ⊆ X := filter_subset _ _
  have cnt : C.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra! ne
    have t := f.plusPair3 sx cap (s hi) (s hj) ne
    have u := lightPair few (s hi) (s hj) ne
    have a := f.dg (s hi)
    have b := f.dg (s hj)
    have p : gap G X Y i = 1 := (mem_filter.mp hi).2
    have q : gap G X Y j = 1 := (mem_filter.mp hj).2
    omega
  have free : Free G C := by
    intro i a j b e
    exact e.ne (card_le_one.mp cnt i a j b)
  have cost : (∑ i ∈ C, gap G X Y i) ≤ 3 := by
    rw [sum_congr rfl (show ∀ i ∈ C, gap G X Y i = 1 from fun i h => (mem_filter.mp h).2),
      sum_const,smul_eq_mul]
    omega
  have touch (i : V) (h : i ∈ X \ C) : nb G X i ⊆ C := by
    intro j r
    obtain ⟨hi,n⟩ := mem_sdiff.mp h
    obtain ⟨hj,e⟩ := mem_filter.mp r
    have a := f.strict3 sx hi
    have b := f.strict3 sx hj
    have m : gap G X Y i ≠ 1 := fun z => n (mem_filter.mpr ⟨hi,z⟩)
    apply mem_filter.mpr
    refine ⟨hj,?_⟩
    by_cases v : gap G X Y i = 2
    · exact f.center3 sx sy cap few hi v hj e
    by_contra! no
    by_cases w : gap G X Y j = 2
    · exact m (f.center3 sx sy cap few hj w hi e.symm)
    have x := f.lowPair3 sy hi hj e (by omega) (by omega)
    have y := f.lowPair3 sy hj hi e.symm (by omega) (by omega)
    have z := f.plusPair3 sx cap hi hj e.ne
    omega
  have n := card_sdiff_of_subset s
  have lower := f.surplus3 sx cap (show X \ C ⊆ X from sdiff_subset)
  have upper := f.capacity sy free cost sdiff_subset touch (fun _ h => f.turn.ct3 sx h)
    (fun x h => cap x (mem_sdiff.mp h).1) (by omega)
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.neighborSix3
#print axioms SixRoots.Pivot.Case.sixSmall3
#print axioms SixRoots.Pivot.Case.center3
#print axioms SixRoots.Pivot.Case.unready3
