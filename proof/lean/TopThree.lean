-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import TopCore
/-!
Excluding edges whose two endpoints both have neighborhood deficit three
on the 12-side of a light optimum. The real-valued pair bound is used
only in its cleared integer form from PairSupport.
-/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y P : S}

theorem closedRow (G : Graph) (s : P ⊆ X) {x : V} (h : nb G X x ⊆ P) :
    d G X x = d G P x :=
  congrArg card (Subset.antisymm
    (show nb G X x ⊆ nb G P x from fun _ v => mem_filter.mpr ⟨h v,(mem_filter.mp v).2⟩)
    (filter_subset_filter _ s))

theorem Case.smallZone (f : Case G X Y 2) (sx : X.card = 12) (sy : Y.card = 13)
    (s : P ⊆ X) (closed : ∀ x ∈ P, nb G X x ⊆ P)
    (high : ∀ x ∈ P, ∀ y ∈ P, G.Adj x y → gap G X Y x ≤ 2 ∨ gap G X Y y ≤ 2)
    (cap : ∀ x ∈ P, d G Y x ≤ 6)
    (count : P.card = 10) (large : 60 ≤ inc G P Y)
    (few : inc G P P ≤ 12) : False := by
  let L := P.filter fun x => gap G X Y x ≤ 2
  have sl : L ⊆ P := filter_subset _ _
  have eq (x : V) (hx : x ∈ P) : d G Y x = 6 := by
    have b := sum_cap G (X:=P.erase x) (Y:=Y) (m:=6)
      (fun y hy => cap y (mem_erase.mp hy).2)
    rw [card_erase_of_mem hx,count] at b
    have e : inc G P Y = d G Y x + inc G (P.erase x) Y := by
      rw [← sum_d,← sum_d,← add_sum_erase _ _ hx]
    have t := cap x hx
    omega
  have heavy (x : V) (hx : x ∈ L) : 4 ≤ d G P x := by
    obtain ⟨xp,t⟩ := mem_filter.mp hx
    have e := eq x xp
    have w := f.dg (s xp)
    rw [closedRow G s (closed x xp)] at w
    omega
  have short : L.card ≤ 1 := by
    by_contra! n
    obtain ⟨x,xl,y,yl,h⟩ := one_lt_card.mp n
    have a := pairIncident G (sl xl) (sl yl) h
    have b := heavy x xl
    have c := heavy y yl
    omega
  have ind : Free G L := by
    intro x hx y hy e
    have t := one_lt_card.mpr ⟨x,hx,y,hy,e.ne⟩
    omega
  have allow : (∑ z ∈ L, gap G X Y z) ≤ 2 := by
    have t := sum_le_sum (s:=L) (fun z hz => show gap G X Y z ≤ 2 from (mem_filter.mp hz).2)
    rw [sum_const,smul_eq_mul] at t
    omega
  have touch : ∀ x ∈ P \ L, nb G X x ⊆ L := by
    intro x hx y hy
    obtain ⟨xp,xl⟩ := mem_sdiff.mp hx
    have yp := closed x xp hy
    have h := high x xp y yp (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨yp,h.resolve_left fun t => xl (mem_filter.mpr ⟨xp,t⟩)⟩
  have floor := sum_floor G (X:=P \ L) (Y:=Y) (m:=6)
    (fun x h => (eq x (mem_sdiff.mp h).1).ge)
  have n := card_sdiff_of_subset sl
  have a := f.capacity sy ind allow (sdiff_subset.trans s) touch
    (fun y h => f.turn.ct2 sx h) (fun x h => cap x (mem_sdiff.mp h).1) (by omega)
  omega

theorem Case.noTriple2 (f : Case G X Y 2) (sx : X.card = 12) (sy : Y.card=13)
    (cap : ∀ x ∈ X, d G Y x ≤ 6) (few : inc G X X ≤ 14)
    {i j : V} (hi : i∈X) (hj : j∈X) (e:G.Adj i j)
    (a:gap G X Y i = 3) (b:gap G X Y j = 3) : False := by
  let Q := threeZone G X Y
  let P := X \ Q
  have sub : Q ⊆ X := filter_subset _ _
  have ps : P ⊆ X := sdiff_subset
  have qi : i ∈ Q := mem_filter.mpr ⟨hi,a,j,hj,e,b⟩
  have qj : j ∈ Q := mem_filter.mpr ⟨hj,b,i,hi,e.symm,a⟩
  have two : 1 < Q.card := one_lt_card.mpr ⟨i,qi,j,qj,e.ne⟩
  have np : P.card = 12-Q.card := by rw [← sx]; exact card_sdiff_of_subset sub
  have closed (x : V) (hx : x ∈ P) : nb G X x ⊆ P := f.zoneExterior sy hx
  have high (x : V) (hx : x ∈ P) (y : V) (hy : y ∈ P) (adj : G.Adj x y) :
      gap G X Y x ≤ 2 ∨ gap G X Y y ≤ 2 := by
    by_contra! g
    have v := f.adjacent (ps hx) (ps hy) adj
    exact (mem_sdiff.mp hx).2
      (mem_filter.mpr ⟨ps hx,by omega,y,ps hy,adj,by omega⟩)
  have localRow (x : V) (hx : x ∈ Q) : d G Q x + 3 = d G Y x := by
    have g : gap G X Y x = 3 := (mem_filter.mp hx).2.1
    have t := f.dg (sub hx)
    rwa [closedRow G sub (f.zoneClosed sy hx),g] at t
  have sm (x : V) (hx : x ∈ Q) : d G Q x ≤ 3 := by
    have p := cap x (sub hx)
    have r := localRow x hx
    omega
  have w := sum_congr (s₁:=Q) (s₂:=Q) rfl localRow
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_d,sum_d] at w
  have c := pieces G X sub
  rw [closedIncidence G sub (fun _ h => f.zoneClosed sy h),
    closedIncidence G ps closed] at c
  have t : inc G X Y = inc G Q Y + inc G P Y := pieces G Y sub
  have highE := f.high
  have r := sum_cap G (X:=P) (Y:=Y) (m:=6) (fun x h => cap x (ps h))
  have small : Q.card ≤ 6 := by
    have l := card_le_card sub
    omega
  have tiny : Q.card ≤ 4 → inc G Q Q ≤ (Q.card-1)*2 ∨
      Q.card = 4 ∧ inc G Q Q ≤ 8 := by
    intro u
    have z := f.zoneShort sub
    interval_cases Q.card <;> omega
  by_cases n : Q.card = 2
  · have u := tiny (by omega)
    exact f.smallZone sx sy ps closed high (fun x h => cap x (ps h))
      (by omega) (by omega) (by omega)
  have four : 4 ≤ Q.card := by
    by_contra! l
    have u := tiny (by omega)
    omega
  have empty (x : V) (hx : x ∈ P) : 3 ≤ gap G X Y x := by
    have v := sum_cap G (X:=P.erase x) (Y:=Y) (m:=6) (fun y h =>
      cap y (ps (mem_erase.mp h).2))
    rw [card_erase_of_mem hx] at v
    have u : inc G P Y = d G Y x + inc G (P.erase x) Y := by
      rw [← sum_d,← sum_d,← add_sum_erase _ _ hx]
    have q := insideFree G (singleton_subset_iff.mpr hx) (by simp [Free])
    rw [← sum_d G {x} P,sum_singleton] at q
    have h := f.dg (ps hx)
    rw [closedRow G ps (closed x hx)] at h
    by_cases g : Q.card ≤ 4
    · have z := tiny g
      omega
    omega
  have touch (x : V) (hx : x ∈ P) : nb G X x ⊆ (∅:S) := by
    intro y hy
    have yp := closed x hx hy
    have z := high x hx y yp (mem_filter.mp hy).2
    have u := empty x hx
    have v := empty y yp
    omega
  have cover (x : V) (hx : x ∈ P) (y : V) (hy : y ∈ P) (_ : x ≠ y) :
      (nb G Y x ∪ nb G Y y).card ≤ 8 := by
    have h := f.unionBound (L:=∅) (by simp [Free]) (by simp)
      (ps hx) (ps hy) (touch x hx) (touch y hy)
    omega
  have width (y : V) (_ : y ∈ Y) : d G (X \ P) y ≤ 3 := by
    rw [show X \ P = Q from Finset.sdiff_sdiff_eq_self sub]
    let N := nb G Q y
    have sq : N ⊆ Q := filter_subset _ _
    have ind : Free G N := fun x hx z hz => f.ind y x
      (filter_subset_filter _ sub hx) z (filter_subset_filter _ sub hz)
    have ax := outsideFree G (show Q \ N ⊆ Q from sdiff_subset)
      (by rw [Finset.sdiff_sdiff_eq_self sq];exact ind)
    have bx := sum_cap G (X:=Q \ N) (Y:=Q) (m:=3) (fun x h => sm x (mem_sdiff.mp h).1)
    rw [card_sdiff_of_subset sq] at bx
    change N.card ≤ 3
    omega
  have five : Q.card = 5 → inc G Q Q ≤ 12 := by
    intro n5
    by_cases low : ∀ x ∈ Q, d G Q x ≤ 2
    · have l := sum_cap G low
      omega
    push Not at low
    obtain ⟨y,_,high5⟩ := low
    let N := nb G Q y
    have sq : N ⊆ Q := filter_subset _ _
    have ind : Free G N := fun x hx z hz => f.ind y x
      (filter_subset_filter _ sub hx) z (filter_subset_filter _ sub hz)
    have ax := outsideFree G (show Q \ N ⊆ Q from sdiff_subset)
      (by rw [Finset.sdiff_sdiff_eq_self sq];exact ind)
    have bx := sum_cap G (X:=Q \ N) (Y:=Q) (m:=3) (fun x h => sm x (mem_sdiff.mp h).1)
    rw [card_sdiff_of_subset sq] at bx
    change 2 < N.card at high5
    omega
  have contradiction := f.support20 sy ps cover width
  rw [np] at contradiction
  interval_cases Q.card <;> omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.closedRow
#print axioms SixRoots.Pivot.Case.smallZone
#print axioms SixRoots.Pivot.Case.noTriple2
