-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Balance
/-!
six-reference. Unbalanced optimums at allowance three.
At a 14 versus 11 split, charge every incidence at a six-crossing vertex
to its other endpoint. One row must be strictly below its cap.
-/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y : S}

theorem Case.eleven3 (f : Case G X Y 3) : 11 ≤ Y.card := by
  have a := f.size
  have b := f.rev.seven
  have c := f.high
  have v (i : V) (hi : i ∈ X) (s : Y.card ≤ 9 + gap G X Y i) :
      6 + d G Y i ≤ Y.card := by
    by_cases z : d G X i = 0
    · have x := f.dg hi
      have y := f.limit hi
      omega
    obtain ⟨j,r⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
    obtain ⟨u,w⟩ := mem_filter.mp r
    have x := f.smallProduct hi u w (by omega)
    omega
  by_contra! low
  by_cases s : Y.card ≤ 9
  · have h : ∀ i ∈ X, d G Y i ≤ 3 := fun i hi => by
      have := v i hi (by omega)
      omega
    have z := sum_le_sum h
    rw [sum_d,sum_const,smul_eq_mul] at z
    omega
  have h : ∀ i ∈ X, 5*d G Y i ≤ 20 + d G X i := by
    intro i hi
    have u := f.dg hi
    have w := f.cap11 i
    by_cases t : gap G X Y i = 0
    · omega
    have := v i hi (by omega)
    omega
  have z := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,sum_d,sum_d,sum_const,smul_eq_mul] at z
  have e := f.opt
  have l := f.loss
  have x : X.card = 15 := by omega
  omega

theorem Case.six3 (f : Case G X Y 3) (sz : Y.card = 11) {i : V} (hi : i ∈ X)
    (high : 6 ≤ d G Y i) :
    d G Y i = 6 ∧ d G X i = 5 ∧ gap G X Y i = 1 := by
  have u := f.dg hi
  have w := f.cap11 i
  have m := f.limit hi
  by_cases r : 2 ≤ gap G X Y i
  · obtain ⟨j,a⟩ := card_pos.mp (show 0 < d G X i by omega)
    obtain ⟨v,b⟩ := mem_filter.mp a
    have x := f.smallProduct hi v b (by omega)
    omega
  omega

theorem Case.sixNeighbor3 (f : Case G X Y 3) (sz : Y.card = 11)
    {i j : V} (hi : i ∈ X) (c : d G Y i = 6) (hj : j ∈ X) (e : G.Adj i j) :
    d G Y j ≤ 4 := by
  obtain ⟨_,w,t⟩ := f.six3 sz hi c.ge
  have b := f.cap19 e
  have v := f.dg hj
  by_contra! big
  have a := f.smallProduct hj hi e.symm (by omega)
  omega

theorem Case.five3 (f : Case G X Y 3) (sz : Y.card = 11) {i : V} (hi : i ∈ X) :
    d G Y i ≤ 5 := by
  by_contra! high
  obtain ⟨six,five,one⟩ := f.six3 sz hi high
  obtain ⟨j,hj,e,m,b⟩ := f.pivot hi (by omega)
  have pos : 0 < gap G X Y j := by
    by_contra! low
    rw [show gap G X Y j = 0 by omega,mul_zero] at b
    omega
  let H := X.filter (fun x => d G Y x = 6)
  have sub : H ⊆ X := filter_subset _ _
  have incH : inc G X H = H.card * 5 := by
    rw [sym,← sum_d]
    have cost (x : V) (hx : x ∈ H) : d G X x = 5 := by
      obtain ⟨v,w⟩ := mem_filter.mp hx
      exact (f.six3 sz v w.ge).2.1
    rw [sum_congr rfl cost,sum_const,smul_eq_mul]
  have empty (x : V) (hx : x ∈ X) (big : 5 ≤ d G Y x) :
      d G H x = 0 ∧ ¬ G.Adj i x := by
    constructor
    · apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨u,v⟩ := mem_filter.mp hz
      have := f.sixNeighbor3 sz (sub u) (mem_filter.mp u).2 hx v.symm
      omega
    · intro edge
      have := f.sixNeighbor3 sz hi six hx edge
      omega
  have deg (x : V) : d G H x ≤ d G X x := card_le_card (filter_subset_filter _ sub)
  have total :
      ∑ x ∈ X, (5*d G Y x + d G H x + if G.Adj i x then 1 else 0) <
        ∑ x ∈ X, (25 + 5 * (if d G Y x = 6 then 1 else 0)) := by
    apply sum_lt_sum
    · intro x hx
      by_cases big : 5 ≤ d G Y x
      · obtain ⟨a,t⟩ := empty x hx big
        rw [a,if_neg t]
        by_cases v : 6 ≤ d G Y x
        · rw [(f.six3 sz hx v).1,if_pos rfl]
        · split <;> omega
      · have u := deg x
        have z := f.stable hx
        split <;> split <;> omega
    · refine ⟨j,hj,?_⟩
      have t := f.sixNeighbor3 sz hi six hj e
      have u := deg j
      have z := f.dg hj
      rw [if_pos e,if_neg (show d G Y j ≠ 6 by omega)]
      omega
  simp only [sum_add_distrib,← mul_sum,sum_d,sum_boole,sum_const,smul_eq_mul,
    Nat.cast_id] at total
  change 5*inc G X Y + inc G X H + d G X i < X.card * 25 + 5*H.card at total
  rw [incH] at total
  have w := f.high
  have x := f.size
  omega

theorem Case.most3 (f : Case G X Y 3) (sz : Y.card = 11) :
    (X.filter (fun x => d G Y x < 5)).card ≤ 1 := by
  have h : ∀ i ∈ X, d G Y i + (if d G Y i < 5 then 1 else 0) ≤ 5 := by
    intro i hi
    have a := f.five3 sz hi
    split <;> omega
  have z := sum_le_sum h
  rw [sum_add_distrib,sum_d,sum_boole,Nat.cast_id,sum_const,smul_eq_mul] at z
  have a := f.size
  have b := f.high
  omega

theorem Case.ready3 (f : Case G X Y 3) (sz : Y.card = 11) {i : V} (hi : i ∈ X)
    (five : d G Y i = 5) (pos : 0 < gap G X Y i) : Ready G X Y i := by
  refine ⟨by omega,?_⟩
  intro z hz
  by_contra! nz
  obtain ⟨j,hj,e,m,_⟩ := f.pivot hi (card_pos.mpr ⟨z,hz⟩)
  have mex := m z hz
  have q := f.adjacent hi hj e
  have bound := f.star hi hj e m (by omega)
  have vals : gap G X Y i = 1 ∧ gap G X Y j = 2 := by
    have lim : gap G X Y j ≤ 3 := by omega
    interval_cases gap G X Y j <;> omega
  have low : d G Y j < 5 := by
    have := f.smallProduct hj hi e.symm (by omega)
    omega
  have size : ((nb G X i).erase j).card = 3 := by
    rw [card_erase_of_mem (show j ∈ nb G X i from mem_filter.mpr ⟨hj,e⟩)]
    change d G X i - 1 = 3
    have := f.dg hi
    omega
  have small : ∀ x ∈ (nb G X i).erase j, gap G X Y x ≤ 1 := by
    intro x h
    obtain ⟨ne,a⟩ := mem_erase.mp h
    obtain ⟨u,v⟩ := mem_filter.mp a
    by_contra! high
    have t := f.smallProduct u hi v.symm (by omega)
    exact ne (card_le_one.mp (f.most3 sz)
      x (mem_filter.mpr ⟨u,by omega⟩) j (mem_filter.mpr ⟨hj,low⟩))
  have cheap := sum_le_sum small
  rw [sum_const,smul_eq_mul,size] at cheap
  have t := f.pair hi hj e (Subset.refl _) cheap
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.eleven3
#print axioms SixRoots.Pivot.Case.six3
#print axioms SixRoots.Pivot.Case.sixNeighbor3
#print axioms SixRoots.Pivot.Case.five3
#print axioms SixRoots.Pivot.Case.most3
#print axioms SixRoots.Pivot.Case.ready3
