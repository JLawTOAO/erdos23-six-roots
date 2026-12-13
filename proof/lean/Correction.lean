-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Optimum
/-! An error of a pivot rule can be left in place at its true cost.
Each retained pivot also uses a root, even if it already has the right color. -/
namespace SixRoots.Pivot
open Finset Greedy Project Side
open scoped Classical
variable {G : Graph} {X Y U R : S} {k : ℕ}

theorem Frame.long (f : Frame G X Y k) (s : U ⊆ X)
    (ind : Free G U) (cheap : (∑ i ∈ U, gap G X Y i) ≤ k)
    (sep : ∀ x ∈ X \ U, x ∉ R → ∀ y ∈ Y ∪ U, y ∉ R →
      (∀ r ∈ R, G.Adj x r ↔ G.Adj y r) → False) : 7 ≤ R.card := by
  by_contra! low
  obtain ⟨p,q⟩ := f.partition s
  let c : V → Bool := fun i => decide (i ∈ Y ∪ U)
  have l (x : V) (h : x ∈ X \ U) : c x = false := decide_eq_false (disjoint_left.mp p h)
  have r (y : V) (h : y ∈ Y ∪ U) : c y = true := decide_eq_true h
  have det : Determines G R c := by
    intro i hi j hj e
    have part (x : V) : x ∈ X \ U ∨ x ∈ Y ∪ U :=
      mem_union.mp (q.symm ▸ mem_univ x : x ∈ X \ U ∪ (Y ∪ U))
    rcases part i with a|a <;> rcases part j with b|b
    · rw [l i a,l j b]
    · exact (sep i a hi j b hj e).elim
    · exact (sep j b hj i a hi fun t u => (e t u).symm).elim
    · rw [r i a,r j b]
  have e := f.bad R (by omega) c det
  rw [losses G p q c l r,f.price s ind] at e
  omega

theorem Frame.seven (f : Frame G X Y k) : 7 ≤ X.card := by
  apply f.long (empty_subset X) (by simp [Free]) (by simp)
  exact fun _ h n => (n (mem_sdiff.mp h).1).elim

/-- A singleton pivot or a union of several neighborhoods. The uncorrected
internal errors U cannot include any pivot. -/
theorem Frame.fixX (f : Frame G X Y k) {T H C : S} (ts : T ⊆ X)
    (hs : ∀ x ∈ X, x ∈ H ↔ ∃ t ∈ T, G.Adj x t)
    (cs : ∀ y ∈ Y, y ∈ C ↔ ∃ t ∈ T, G.Adj y t)
    (s : U ⊆ X) (ind : Free G U) (cheap : (∑ i ∈ U, gap G X Y i) ≤ k)
    (use : U ⊆ H) :
    7 ≤ (T ∪ (H \ U) ∪ (Y \ C)).card := by
  apply f.long s ind cheap
  intro x hx nx y hy ny e
  have hit : ∃ t ∈ T, G.Adj y t := by
    rcases mem_union.mp hy with a|a
    · exact (cs y a).mp (of_not_not fun m => ny (mem_union_right _ (mem_sdiff.mpr ⟨a,m⟩)))
    · exact (hs y (s a)).mp (use a)
  obtain ⟨t,ht,b⟩ := hit
  obtain ⟨i,j⟩ := mem_sdiff.mp hx
  have a := (e t (mem_union_left _ (mem_union_left _ ht))).mpr b
  exact nx (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨(hs x i).mpr ⟨t,ht,a⟩,j⟩)))

theorem Frame.fixY (f : Frame G X Y k) {T H C : S}
    (hs : ∀ x ∈ X, x ∈ H ↔ ∃ t ∈ T, G.Adj x t)
    (cs : ∀ y ∈ Y, y ∈ C ↔ ∃ t ∈ T, G.Adj y t)
    (s : U ⊆ Y) (ind : Free G U) (cheap : (∑ i ∈ U, gap G Y X i) ≤ k)
    (use : U ⊆ Y \ C) :
    7 ≤ (T ∪ H ∪ ((Y \ C) \ U)).card := by
  apply f.rev.long s ind cheap
  intro y hy ny x hx nx e
  obtain ⟨a,b⟩ := mem_sdiff.mp hy
  have hit : ∃ t ∈ T, G.Adj y t :=
    (cs y a).mp (of_not_not fun m => ny (mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a,m⟩,b⟩)))
  obtain ⟨t,ht,r⟩ := hit
  have w := (e t (mem_union_left _ (mem_union_left _ ht))).mp r
  rcases mem_union.mp hx with v|v
  · exact nx (mem_union_left _ (mem_union_right _ ((hs x v).mpr ⟨t,ht,w⟩)))
  · exact (mem_sdiff.mp (use v)).2 ((cs x (s v)).mpr ⟨t,ht,w⟩)

theorem one (G : Graph) (X : S) (i : V) :
    ∀ x ∈ X, x ∈ nb G X i ↔ ∃ t ∈ ({i} : S), G.Adj x t := by
  intro x h
  simp [nb,h,G.adj_comm i x]

theorem two (G : Graph) (X : S) (i j : V) :
    ∀ x ∈ X, x ∈ nb G X i ∪ nb G X j ↔ ∃ t ∈ ({i,j} : S), G.Adj x t := by
  intro x h
  simp [nb,h,G.adj_comm i x,G.adj_comm j x]

theorem Frame.limit (f : Frame G X Y k) {i : V} (h : i ∈ X) :
    gap G X Y i + 6 ≤ Y.card := by
  have z := f.fixX (singleton_subset_iff.mpr h) (one G X i) (one G Y i)
    (empty_subset X) (by simp [Free]) (by simp) (empty_subset _)
  rw [sdiff_empty] at z
  have u := card_union_le ({i} : S) (nb G X i)
  have v := card_union_le (({i} : S) ∪ nb G X i) (Y \ nb G Y i)
  rw [card_singleton] at u
  rw [card_sdiff_of_subset (show nb G Y i ⊆ Y from filter_subset _ _)] at v
  have t := f.dg h
  have w := card_le_card (show nb G Y i ⊆ Y from filter_subset _ _)
  unfold d at t
  omega

theorem Frame.missed (f : Frame G X Y k) {i y : V} (h : i ∈ X)
    (top : gap G X Y i + 6 = Y.card) (v : y ∈ Y) (miss : ¬G.Adj i y) :
    k < gap G Y X y := by
  by_contra! cheap
  have sub : ({y} : S) ⊆ Y \ nb G Y i :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨v,fun b => miss (mem_filter.mp b).2⟩)
  have z := f.fixY (one G X i) (one G Y i) (singleton_subset_iff.mpr v)
    (by simp [Free]) (by simpa using cheap) sub
  have u := card_union_le ({i} : S) (nb G X i)
  have w := card_union_le (({i} : S) ∪ nb G X i) ((Y \ nb G Y i) \ {y})
  rw [card_singleton] at u
  rw [card_sdiff_of_subset sub,card_singleton,card_sdiff_of_subset
    (show nb G Y i ⊆ Y from filter_subset _ _)] at w
  have t := f.dg h
  have a := card_le_card sub
  rw [card_singleton,card_sdiff_of_subset (show nb G Y i ⊆ Y from filter_subset _ _)] at a
  unfold d at t
  omega
end SixRoots.Pivot
#print axioms SixRoots.Pivot.Frame.long
#print axioms SixRoots.Pivot.Frame.seven
#print axioms SixRoots.Pivot.Frame.fixX
#print axioms SixRoots.Pivot.Frame.fixY
#print axioms SixRoots.Pivot.Frame.limit
#print axioms SixRoots.Pivot.Frame.missed
