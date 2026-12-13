-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeBalance
import Pool
import Anchor
/-!
The size-ten side cannot occur at allowance two. The one-reference
neighborhood inequality is valid for every allowance.
-/
namespace SixRoots.Pivot
open Finset Greedy Project Side
open scoped Classical
variable {G : Graph} {X Y : S} {k : ℕ}

theorem Frame.neighborhood (f : Frame G X Y k) (i : V) :
    inc G (nb G univ i) univ + (k+1) ≤ inc G X Y := by
  let N := nb G univ i
  have free : Free G N := by
    intro a ha b hb e
    exact f.tf {i,a,b} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2,e⟩)
  have p : Disjoint N (univ \ N) := disjoint_left.mpr fun _ h v => (mem_sdiff.mp v).2 h
  have q : N ∪ (univ \ N) = univ := union_sdiff_of_subset (subset_univ N)
  let c : V → Bool := fun x => decide (x ∈ N)
  have a : Determines G {i} c := by
    intro x _ y _ w
    have v := w i (mem_singleton_self _)
    apply Bool.eq_iff_iff.mpr
    simpa [c,N,nb,G.adj_comm i x,G.adj_comm i y] using v
  have low := f.bad {i} (by simp) c a
  rw [losses G p.symm ((union_comm _ _).trans q) c
    (fun _ h => decide_eq_false (mem_sdiff.mp h).2) (fun _ h => decide_eq_true h),
    to_zero G N free] at low
  have b := Greedy.split G p q
  rw [to_zero G N free] at b
  have u := pieces G N (subset_univ N)
  rw [to_zero G N free,sym G univ N,sym G (univ \ N) N] at u
  have v := f.cross
  change inc G N univ + (k+1) ≤ inc G X Y
  omega

theorem Case.eleven2 (f : Case G X Y 2) : 11 ≤ Y.card := by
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
  let H := X.filter (fun x => 5 ≤ d G Y x)
  have sub : H ⊆ X := filter_subset _ _
  have high (x : V) (h : x ∈ H) : d G X x = 5 ∧ d G Y x = 5 := by
    obtain ⟨u,w⟩ := mem_filter.mp h
    have y := f.dg u
    have z := f.cap11 x
    by_cases q : gap G X Y x = 0
    · omega
    have t := v x u (by omega)
    omega
  have ind : Free G H := by
    intro i hi j hj e
    have u := f.cap19 e
    have t := high i hi
    have z := high j hj
    omega
  have count := sum_floor G (X:=H) (m:=5) (fun x h => (high x h).1.ge)
  have x := insideFree G sub ind
  have y := f.opt
  have l := f.loss
  have m := sum_cap G (X:=H) (m:=5) (fun x h => (high x h).2.le)
  have n := sum_cap G (X:=X \ H) (Y:=Y) (m:=4) (by
    intro i h
    obtain ⟨u,w⟩ := mem_sdiff.mp h
    by_contra! big
    exact w (mem_filter.mpr ⟨u,big⟩))
  rw [pieces G Y sub] at c
  rw [card_sdiff_of_subset sub] at n
  omega

theorem Frame.raised2 (f : Frame G X Y 2) (sz : Y.card = 11) {i z j : V}
    (hi : i ∈ X) (pos : 0 < gap G X Y i)
    (a : z ∈ nb G X i) (zero : gap G X Y z = 0)
    (b : j ∈ nb G X i) (ne : j ≠ z) :
    d G Y i + gap G X Y j ≤ 5 := by
  obtain ⟨hz,iz⟩ := mem_filter.mp a
  obtain ⟨hj,ij⟩ := mem_filter.mp b
  have sub : ({z} : S) ⊆ X := singleton_subset_iff.mpr hz
  have free : Free G {z} := by simp [Free]
  have tight : ∀ x ∈ ({z} : S), gap G X Y x = 0 := by simpa using zero
  have u : i ∈ X \ ({z} : S) := mem_sdiff.mpr ⟨hi,by simpa using iz.ne⟩
  have v : j ∈ X \ ({z} : S) := mem_sdiff.mpr ⟨hj,by simpa using ne⟩
  have ds := (f.dis.mono_left sub).symm
  have n := card_union_of_disjoint ds
  rw [card_singleton] at n
  have d1 := f.delta sub free tight i u
  have d2 := f.delta sub free tight j v
  have one : d G {z} i = 1 := by
    have eq : nb G {z} i = {z} := filter_eq_self.mpr (by simpa using iz)
    unfold d
    rw [eq,card_singleton]
  rw [one] at d1
  have e := (f.shift sub free tight).smallProduct u v ij (by omega)
  rw [plus G i ds,one] at e
  omega

theorem Case.six2 (f : Case G X Y 2) (sz : Y.card = 11) {i : V} (hi : i ∈ X)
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

theorem Case.sixNeighbor2 (f : Case G X Y 2) (sz : Y.card = 11)
    {i j : V} (hi : i ∈ X) (c : d G Y i = 6) (hj : j ∈ X) (e : G.Adj i j) :
    d G Y j ≤ 4 := by
  obtain ⟨_,w,t⟩ := f.six2 sz hi c.ge
  have b := f.cap19 e
  have v := f.dg hj
  by_contra! big
  have a := f.smallProduct hj hi e.symm (by omega)
  omega

theorem Case.sixLow2 (f : Case G X Y 2) (sz : Y.card = 11)
    {i j : V} (hi : i ∈ X) (c : d G Y i = 6) (hj : j ∈ X) (e : G.Adj i j) :
    d G X j ≤ 3 := by
  have low := f.sixNeighbor2 sz hi c hj e
  have eq := f.dg hj
  by_contra! high
  obtain ⟨_,h,t⟩ := f.six2 sz hi c.ge
  have extra : ∃ x ∈ nb G X i, x ≠ j := by
    by_contra! none
    have sub : nb G X i ⊆ {j} := fun _ a => mem_singleton.mpr (none _ a)
    have v := card_le_card sub
    rw [card_singleton] at v
    change d G X i ≤ 1 at v
    omega
  obtain ⟨x,a,b⟩ := extra
  have w := f.raised2 sz hi (by omega) (mem_filter.mpr ⟨hj,e⟩) (by omega) a b
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Frame.neighborhood
#print axioms SixRoots.Pivot.Case.eleven2
#print axioms SixRoots.Pivot.Frame.raised2
#print axioms SixRoots.Pivot.Case.six2
#print axioms SixRoots.Pivot.Case.sixNeighbor2
#print axioms SixRoots.Pivot.Case.sixLow2
