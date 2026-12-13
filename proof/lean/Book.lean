-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Balance
namespace SixRoots.Pivot
open Finset Greedy Project Side
open scoped Classical
variable {G : Graph} {X Y U : S} {k : ℕ}

theorem pieces (G : Graph) (Y : S) (s : U ⊆ X) :
    inc G X Y = inc G U Y + inc G (X \ U) Y := by
  rw [← sum_d,← sum_d,← sum_d,add_comm, sum_sdiff s]

theorem outsideFree (G : Graph) (s : U ⊆ X) (ind : Free G (X \ U)) :
    inc G X X ≤ 2*inc G U X := by
  have a := pieces G X s
  have b := pieces G (X \ U) s
  rw [to_zero G _ ind,sym G X (X \ U)] at b
  have c : inc G U (X \ U) ≤ inc G U X := Greedy.mono (Subset.refl _) sdiff_subset
  omega

theorem insideFree (G : Graph) (s : U ⊆ X) (ind : Free G U) :
    2*inc G U X ≤ inc G X X := by
  have a := pieces G X s
  have b := pieces G U s
  rw [to_zero G _ ind,sym G X U] at b
  have c : inc G (X \ U) U ≤ inc G (X \ U) X := Greedy.mono (Subset.refl _) s
  omega

theorem sum_cap (G : Graph) {m : ℕ} (u : ∀ i ∈ X, d G Y i ≤ m) :
    inc G X Y ≤ X.card*m := by
  rw [← sum_d]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum u

theorem sum_floor (G : Graph) {m : ℕ} (u : ∀ i ∈ X, m ≤ d G Y i) :
    X.card*m ≤ inc G X Y := by
  rw [← sum_d]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum u

theorem Frame.boundary (f : Frame G X Y k) {i : V} (h : i ∈ X) (r : Ready G X Y i) :
    ∃ L ⊆ Y, L.card = 6 ∧ Free G (Y \ L) ∧ (∀ j ∈ L, k < gap G Y X j) := by
  have s : nb G Y i ⊆ Y := filter_subset _ _
  refine ⟨Y \ nb G Y i,sdiff_subset,?_,?_,?_⟩
  · have v := r.1
    unfold d at v
    rw [card_sdiff_of_subset s]
    omega
  · rw [Finset.sdiff_sdiff_eq_self s]
    exact f.rev.ind i
  · intro j hj
    obtain ⟨a,b⟩ := mem_sdiff.mp hj
    have t := f.cover h r a (fun e => b (mem_filter.mpr ⟨a,e⟩))
    omega

theorem Case.largeReady (f : Case G X Y 4) (sz : Y.card = 12) :
    ∃ i ∈ X, Ready G X Y i := by
  by_contra! no
  let H := X.filter (fun i => d G Y i = 6)
  have sub : H ⊆ X := filter_subset _ _
  have count : 5 ≤ H.card := by
    have b := sum_cap G (X:=H) (m:=6) (fun x h => f.ct (sub h) sz.le)
    have a := sum_cap G (X:=X \ H) (Y:=Y) (m:=5) (by
      intro i h
      obtain ⟨hi,m⟩ := mem_sdiff.mp h
      have j : d G Y i ≠ 6 := fun t => m (mem_filter.mpr ⟨hi,t⟩)
      have l := f.ct hi sz.le
      omega)
    rw [card_sdiff_of_subset sub] at a
    have t := f.high
    rw [pieces G Y sub] at t
    have n := f.size
    omega
  have high (i : V) (h : i ∈ H) : 5 ≤ d G X i ∧ d G univ i = 11 := by
    obtain ⟨a,b⟩ := mem_filter.mp h
    have m := f.cap11 i
    have t := f.dg a
    rw [f.total i]
    by_cases pos : 2 ≤ gap G X Y i
    · exfalso
      apply no i a
      refine ⟨by omega,?_⟩
      intro j r
      obtain ⟨u,v⟩ := mem_filter.mp r
      have l := f.smallProduct a u v (by omega)
      omega
    omega
  have free : Free G H := by
    intro i hi j hj e
    have t := f.caps.edge i j e
    rw [(high i hi).2,(high j hj).2] at t
    omega
  have u := insideFree G sub free
  have v := sum_floor G (X:=H) fun i h => (high i h).1
  have t := f.opt
  have b := f.loss
  omega
end SixRoots.Pivot
#print axioms SixRoots.Pivot.pieces
#print axioms SixRoots.Pivot.insideFree
#print axioms SixRoots.Pivot.outsideFree
#print axioms SixRoots.Pivot.Frame.boundary
#print axioms SixRoots.Pivot.Case.largeReady
