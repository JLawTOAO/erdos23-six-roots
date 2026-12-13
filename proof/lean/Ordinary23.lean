-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Pure23
import EdgeFirst
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y : S}

theorem Case.ordinaryImpossible (f : Case G X Y 2) (sz : Y.card = 11)
    (regular : ∀ i ∈ X, d G Y i ≤ 5 ∧
        (d G Y i = 5 → 0 < gap G X Y i → Ready G X Y i)) : False := by
  have sx : X.card = 14 := by have := f.size; omega
  let F := X.filter (fun i => d G Y i = 5)
  let T := F.filter (fun i => gap G X Y i = 0)
  let P := F \ T
  have sf : F ⊆ X := filter_subset _ _
  have st : T ⊆ F := filter_subset _ _
  have sp : P ⊆ X := sdiff_subset.trans sf
  have tX : T ⊆ X := st.trans sf
  have five (i : V) (h : i ∈ F) : d G Y i = 5 := (mem_filter.mp h).2
  have ties (i : V) (h : i ∈ T) : gap G X Y i = 0 := (mem_filter.mp h).2
  have ten (i : V) (h : i ∈ T) : d G X i = 5 := by
    have u := f.dg (tX h)
    rw [ties i h,five _ (st h)] at u
    omega
  have ind : Free G T := by
    intro i a j b e
    have l := f.cap19 e
    rw [ten _ a,ten _ b,five _ (st a),five _ (st b)] at l
    omega
  have k := (f.swap tX ind ties).turn.eleven2
  rw [card_sdiff_of_subset tX,sx] at k
  have nf : 12 ≤ F.card := by
    have a := sum_cap G (X:=X \ F) (Y:=Y) (m:=4) (by
      intro i hi
      obtain ⟨u,v⟩ := mem_sdiff.mp hi
      have l := (regular i u).1
      have m : d G Y i ≠ 5 := fun e => v (mem_filter.mpr ⟨u,e⟩)
      omega)
    have b := sum_cap G (X:=F) (m:=5) fun i h => (five i h).le
    have w := f.high
    rw [pieces G Y sf] at w
    rw [card_sdiff_of_subset sf,sx] at a
    have j := card_le_card sf
    omega
  have np : P.card = F.card - T.card := card_sdiff_of_subset st
  have many : 9 ≤ P.card := by omega
  have ready (i : V) (h : i ∈ P) : Ready G X Y i := by
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    exact (regular i (sp h)).2 (five _ a) (Nat.pos_of_ne_zero
      (fun e => b (mem_filter.mpr ⟨a,e⟩)))
  have high (y : V) (hy : y ∈ Y) : 3 ≤ gap G Y X y := by
    by_contra! low
    have sub : P ⊆ nb G X y := by
      intro i hi
      refine mem_filter.mpr ⟨sp hi,?_⟩
      by_contra n
      have a := f.cover (sp hi) (ready _ hi) hy (fun e => n e.symm)
      omega
    have a : P.card ≤ d G X y := card_le_card sub
    have b := f.rev.dg hy
    have c := f.cap11 y
    omega
  have cap : ∀ x ∈ X, d G Y x ≤ 5 := fun i h => (regular _ h).1
  have fr := f.usedFree sz cap high sp ready
  have touch (i : V) (h : i ∈ P) : nb G X i ⊆ Used G X P := by
    intro j hj
    obtain ⟨a,b⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨a,i,h,b⟩
  have cheap : (∑ z ∈ Used G X P, gap G X Y z) ≤ 2 := by
    apply le_trans _ (Nat.zero_le 2)
    apply le_of_eq
    apply sum_eq_zero
    intro z hz
    obtain ⟨a,i,h,e⟩ := mem_filter.mp hz
    exact (ready _ h).2 z (mem_filter.mpr ⟨a,e⟩)
  have total := sum_floor G (X:=P) (m:=5) (fun i h => (five i (mem_sdiff.mp h).1).ge)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < P.card by omega)
  have test (m : ℕ) (u : ∀ y ∈ Y, d G X y ≤ m) : P.card*5 ≤ 5*m+(P.card-1) := by
    have z := f.span fr cheap sp touch u hj
    rw [sz,five _ (mem_sdiff.mp hj).1] at z
    omega
  have u := test 8 (by
    intro y hy
    by_contra! large
    have := f.eightCap sx high hy (by omega) (.inr (by omega))
    omega)
  obtain ⟨y,hy,large⟩ : ∃ y ∈ Y, 8 ≤ d G X y := by
    by_contra! small
    have := test 7 (fun i hi => by have := small i hi;omega)
    omega
  obtain ⟨a,b⟩ := f.eightCap sx high hy (by omega) (.inr large)
  have r : Ready G Y X y := by
    refine ⟨by omega,fun i h => ?_⟩
    have n : 0 < d G Y y := card_pos.mpr ⟨i,h⟩
    omega
  obtain ⟨L,s,l,w,v⟩ := f.rev.boundary hy r
  have z := sum_cap G (X:=L) (Y:=X) (m:=2) (by
    intro x h
    have j := v x h
    have m := cap x (s h)
    have a' := f.dg (s h)
    omega)
  have c := outsideFree G s w
  have b' := insideFree G tX ind
  have e := sum_floor G (X:=T) (m:=5) fun i h => (ten i h).ge
  omega
end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.ordinaryImpossible
