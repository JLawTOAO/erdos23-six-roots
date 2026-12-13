-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Span
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y U P : S}

theorem Case.fewPure (f : Case G X Y 2) (sz : Y.card = 11)
    (cap : ∀ x ∈ X, d G Y x ≤ 5) (high : ∀ y ∈ Y, 3 ≤ gap G Y X y)
    (s : U ⊆ Y) (pure : ∀ y ∈ U, d G Y y = 0) : U.card ≤ 7 := by
  by_contra! many
  have sx : X.card = 14 := by have := f.size;omega
  let L := Y.filter (fun y => d G Y y = 0)
  have u : U ⊆ L := fun y h => mem_filter.mpr ⟨s h,pure _ h⟩
  have l : L ⊆ Y := filter_subset _ _
  have m := card_le_card u
  have n := card_le_card l
  have rare (y : V) (hy : y ∈ Y) (big : 7 ≤ d G X y) :
      y ∈ L ∧ d G X y ≤ 8 := by
    have d' : d G Y y ≤ 2 := by
      by_cases h : y ∈ L
      · have z : d G Y y = 0 := (mem_filter.mp h).2
        omega
      have sub : nb G Y y ⊆ (Y \ L).erase y := by
        intro z hz
        obtain ⟨a,b⟩ := mem_filter.mp hz
        have t : 0 < d G Y z := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,b.symm⟩⟩
        exact mem_erase.mpr ⟨b.ne.symm,mem_sdiff.mpr ⟨a,fun r => t.ne' (mem_filter.mp r).2⟩⟩
      have t := card_le_card sub
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨hy,h⟩),card_sdiff_of_subset l] at t
      unfold d
      omega
    obtain ⟨a,b⟩ := f.eightCap sx high hy big (.inl d')
    exact ⟨mem_filter.mpr ⟨hy,a⟩,b⟩
  have tot := f.turn.high
  obtain ⟨i,hi,w⟩ : ∃ i ∈ Y, 7 ≤ d G X i := by
    by_contra! low
    have b := sum_cap G (X:=Y) (Y:=X) (m:=6) fun j hj => Nat.le_of_lt_succ (low j hj)
    omega
  have b := sum_cap G (X:=Y \ L) (Y:=X) (m:=6) (by
    intro y hy
    obtain ⟨a,t⟩ := mem_sdiff.mp hy
    by_contra! large
    exact t (rare y a large).1)
  rw [card_sdiff_of_subset l] at b
  have a (z : V) (h : z ∈ L) : nb G Y z ⊆ ∅ :=
    subset_empty.mpr (card_eq_zero.mp (show d G Y z = 0 from (mem_filter.mp h).2))
  obtain ⟨v,t⟩ := rare _ hi w
  have g := f.rev.span (L:=∅) (by simp [Free]) (by simp) l a cap v
  rw [pieces G X l] at tot
  rcases (show d G X i = 7 ∨ d G X i = 8 by omega) with e|e <;>
    rw [e,sx] at g <;> omega

noncomputable def Used (G : Graph) (X P : S) := X.filter (fun z => ∃ i ∈ P, G.Adj i z)

theorem Case.usedFree (f : Case G X Y 2) (sz : Y.card = 11)
    (cap : ∀ x ∈ X, d G Y x ≤ 5) (high : ∀ y ∈ Y, 3 ≤ gap G Y X y)
    (s : P ⊆ X) (good : ∀ i ∈ P, Ready G X Y i) :
    Free G (Used G X P) := by
  have total (a b : V) (ha : a ∈ X) (hb : b ∈ X) (e : G.Adj a b) :
      8 ≤ d G Y a + d G Y b := by
    have sub : ({a,b} : S) ⊆ X := by simp [insert_subset_iff,ha,hb]
    have t := sum_cap G (X:=X \ {a,b}) (Y:=Y) (m:=5) fun _ h => cap _ (mem_sdiff.mp h).1
    rw [card_sdiff_of_subset sub,card_pair e.ne] at t
    have z := f.high
    rw [pieces G Y sub,← sum_d G {a,b},sum_pair e.ne] at z
    have w := f.size
    omega
  have lift {z y : V} (h : z ∈ Used G X P) (w : y ∈ nb G Y z) : d G Y y = 0 := by
    obtain ⟨hz,i,hi,e⟩ := mem_filter.mp h
    obtain ⟨hy,v⟩ := mem_filter.mp w
    have a : ¬G.Adj i y := fun r => f.tf {i,z,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e,r,v⟩)
    have b := f.cover (s hi) (good i hi) hy a
    have c : 0 < d G (nb G X i) y := card_pos.mpr
      ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨hz,e⟩,v.symm⟩⟩
    by_contra! n
    obtain ⟨j,u⟩ := card_pos.mp (Nat.pos_of_ne_zero n)
    obtain ⟨k,l⟩ := mem_filter.mp u
    have t := f.rev.adjacent hy k l
    have r := high j k
    have := f.size
    omega
  intro a ha b hb e
  have u := f.fewPure sz cap high
    (show nb G Y a ∪ nb G Y b ⊆ Y from union_subset (filter_subset _ _) (filter_subset _ _))
    (fun _ w => (mem_union.mp w).elim (lift ha) (lift hb))
  rw [card_union_of_disjoint (f.rev.nodup e)] at u
  exact (not_lt_of_ge u) (total a b (mem_filter.mp ha).1 (mem_filter.mp hb).1 e)
end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.fewPure
#print axioms SixRoots.Pivot.Case.usedFree
