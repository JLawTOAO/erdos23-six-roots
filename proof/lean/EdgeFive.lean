-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeFirst
/-!
A neighborhood cut bounds the sum of degrees of the internal neighbors
by the crossing incidence at the misses. At allowance two this excludes
crossing degree six in a putative fourteen versus eleven split.
-/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y : S} {k : ℕ}

theorem Frame.missBudget (f : Frame G X Y k) (i : V) :
    inc G (nb G X i) univ + (k+1) ≤ inc G (Y \ nb G Y i) X := by
  have eq : nb G univ i = nb G X i ∪ nb G Y i := by
    unfold nb
    rw [← filter_union,f.all]
  have p : Disjoint (nb G X i) (nb G Y i) := f.dis.mono (filter_subset _ _) (filter_subset _ _)
  have a := f.neighborhood i
  rw [eq,← sum_d,sum_union p,sum_d,sum_d,sym G X Y,
    pieces G X (show nb G Y i ⊆ Y from filter_subset _ _)] at a
  have u : inc G (nb G Y i) X ≤ inc G (nb G Y i) univ := Greedy.mono (Subset.refl _) (subset_univ _)
  omega

theorem Case.missSeven2 (f : Case G X Y 2) (sx : X.card = 14)
    {i : V} (hi : i ∈ X) (low : gap G X Y i ≤ 2)
    {j : V} (hj : j ∈ Y \ nb G Y i) : d G X j ≤ 7 := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hj
  have no : ¬G.Adj j i := fun e => b (mem_filter.mpr ⟨a,e.symm⟩)
  by_contra! high
  have t := f.cap11 j
  have g := f.rev.dg a
  have z := f.rev.limit a
  have r (x : V) (h : x ∈ nb G Y j) : d G X j ≤ 8 ∧ gap G Y X x = 0 := by
    obtain ⟨u,v⟩ := mem_filter.mp h
    have m := f.rev.smallProduct a u v (by omega)
    omega
  have c : d G X j ≤ 8 := by
    by_contra! big
    obtain ⟨x,h⟩ := card_pos.mp (show 0 < d G Y j by omega)
    have := (r x h).1
    omega
  have v := f.rev.cover a ⟨by omega,fun x h => (r x h).2⟩ hi no
  omega

theorem Case.five2 (f : Case G X Y 2) (sz : Y.card = 11) {i : V} (hi : i ∈ X) :
    d G Y i ≤ 5 := by
  by_contra! high
  have sx : X.card = 14 := by have := f.size; omega
  obtain ⟨six,five,one⟩ := f.six2 sz hi high
  let A := X.filter fun x => d G Y x = 6
  let H := nb G X i
  let R := X \ H
  have sub : H ⊆ X := filter_subset _ _
  have n : H.card = 5 := five
  have m : R.card = 9 := by rw [show R = X \ H from rfl,card_sdiff_of_subset sub,n,sx]
  have cheap : inc G H Y ≤ 20 := by
    have w := sum_cap G (m:=4) (X:=H) (Y:=Y) fun x hx =>
      f.sixNeighbor2 sz hi six (sub hx) (mem_filter.mp hx).2
    omega
  have budget : inc G H univ ≤ 32 := by
    have a := f.missBudget i
    have b := sum_cap G (X:=Y \ nb G Y i) (Y:=X) (m:=7)
      fun _ h => f.missSeven2 sx hi (by omega) h
    rw [card_sdiff_of_subset (show nb G Y i ⊆ Y from filter_subset _ _),sz] at b
    change (11 - d G Y i)*7 ≥ inc G (Y \ nb G Y i) X at b
    change inc G H univ + (2+1) ≤ inc G (Y \ nb G Y i) X at a
    omega
  have cover : R.filter (fun x => d G Y x = 6) = A := by
    ext x
    simp only [A,R,mem_filter,mem_sdiff]
    refine ⟨fun a => ⟨a.1.1,a.2⟩,fun ⟨hx,b⟩ => ⟨⟨hx,?_⟩,b⟩⟩
    intro h
    have := f.sixNeighbor2 sz hi six hx (mem_filter.mp h).2
    omega
  have price (x : V) (h : x ∈ R) :
      d G Y x ≤ 5 + (if d G Y x = 6 then 1 else 0) ∧
      3*d G Y x + d G A x ≤ 15 + 3*(if d G Y x = 6 then 1 else 0) := by
    have hx := (mem_sdiff.mp h).1
    by_cases z : d G A x = 0
    · by_cases t : 6 ≤ d G Y x
      · rw [(f.six2 sz hx t).1,z,if_pos rfl]
        decide
      split <;> omega
    obtain ⟨u,w⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
    obtain ⟨a,b⟩ := mem_filter.mp w
    obtain ⟨v,c⟩ := mem_filter.mp a
    have lo := f.sixNeighbor2 sz v c hx b.symm
    have ll := f.sixLow2 sz v c hx b.symm
    have p : d G A x ≤ d G X x :=
      card_le_card (filter_subset_filter _ (show A ⊆ X from filter_subset _ _))
    split <;> omega
  have r := sum_le_sum (s:=R) fun x h => (price x h).1
  have t := sum_le_sum (s:=R) fun x h => (price x h).2
  rw [sum_d,sum_add_distrib,sum_const,smul_eq_mul,m,sum_boole,Nat.cast_id,cover] at r
  rw [sum_add_distrib,← mul_sum,sum_d,sum_d,sum_add_distrib,sum_const,
    smul_eq_mul,m,← mul_sum,sum_boole,Nat.cast_id,cover] at t
  have all : inc G X A = A.card*5 := by
    rw [sym,← sum_d]
    have cost (x : V) (hx : x ∈ A) : d G X x = 5 := by
      obtain ⟨v,w⟩ := mem_filter.mp hx
      exact (f.six2 sz v w.ge).2.1
    rw [sum_congr rfl cost,sum_const,smul_eq_mul]
  have h : inc G H A ≤ inc G H X := Greedy.mono (Subset.refl _) (filter_subset _ _)
  have l : inc G H univ = inc G H X + inc G H Y := by
    rw [sym G H univ]
    have v : inc G (X ∪ Y) H = inc G X H + inc G Y H := sum_union f.dis
    rw [f.all,sym G X H,sym G Y H] at v
    exact v
  have e := f.high
  rw [pieces G A sub] at all
  rw [pieces G Y sub] at e
  unfold R at t r
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Frame.missBudget
#print axioms SixRoots.Pivot.Case.missSeven2
#print axioms SixRoots.Pivot.Case.five2
