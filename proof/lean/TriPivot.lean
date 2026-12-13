-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import CapTrial
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y U : S} {i j k l : V}

theorem three (G : Graph) (X : S) (i j k : V) :
    ∀ x ∈ X, x ∈ nb G X i ∪ (nb G X j ∪ nb G X k) ↔ ∃ t ∈ ({i,j,k} : S), G.Adj x t := by
  intro x h
  simp [nb,h,G.adj_comm i x,G.adj_comm j x,G.adj_comm k x]

theorem Base.triple (b : Base G X Y i)
    (hj : j ∈ X) (hk : k ∈ X) (e : G.Adj j k)
    (hl : l ∈ low G X Y) (z : G.Adj j l) (ne : l ≠ k) :
    d G (miss G Y i) j + d G (miss G Y i) k + 1 ≤ d G X j + d G X k := by
  let T : S := {i,j,k}
  let W := nb G X j ∪ nb G X k
  let D := nb G X i ∪ ({l} : S)
  let M := miss G Y i
  let A := nb G M j ∪ nb G M k
  let N := Y \ (nb G Y i ∪ (nb G Y j ∪ nb G Y k))
  have ls : ({l} : S) ⊆ low G X Y := singleton_subset_iff.mpr hl
  obtain ⟨lh,lp⟩ := mem_filter.mp hl
  obtain ⟨u,v⟩ := b.unionLow ls (by simp [Free]) (by simpa using lp)
  have lW : l ∈ W := mem_union_left _ (mem_filter.mpr ⟨lh,z⟩)
  have dx : D ⊆ X := union_subset (filter_subset _ _) (singleton_subset_iff.mpr lh)
  have a : T ⊆ X := by simp [T,insert_subset_iff,b.inside,hj,hk]
  have r : 7 ≤ (T ∪ ((nb G X i ∪ W) \ D) ∪ N).card :=
    b.fixX a (three G X i j k) (three G Y i j k) dx u v
      (union_subset_union (Subset.refl _) (singleton_subset_iff.mpr lW))
  have sub : T ∪ ((nb G X i ∪ W) \ D) ⊆ insert i (W.erase l) := by
    apply union_subset
    · have jW : j ∈ W.erase l :=
        mem_erase.mpr ⟨z.ne,mem_union_right _ (mem_filter.mpr ⟨hj,e.symm⟩)⟩
      have kW : k ∈ W.erase l :=
        mem_erase.mpr ⟨ne.symm,mem_union_left _ (mem_filter.mpr ⟨hk,e⟩)⟩
      simp [T,insert_subset_iff,jW,kW]
    · intro x hx
      obtain ⟨t,m⟩ := mem_sdiff.mp hx
      exact mem_insert_of_mem (mem_erase.mpr
        ⟨fun f => m (mem_union_right _ (mem_singleton.mpr f)),
          (mem_union.mp t).resolve_left fun p => m (mem_union_left _ p)⟩)
  have n : N = M \ A := by
    ext x
    simp only [N,M,A,miss,nb,mem_filter,mem_union,mem_sdiff]
    grind
  have sa : A ⊆ M := union_subset (filter_subset _ _) (filter_subset _ _)
  have ad : A.card = d G M j + d G M k := by
    apply card_union_of_disjoint
    apply disjoint_left.mpr
    intro x h p
    exact b.tf {j,k,x} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨e,(mem_filter.mp h).2,(mem_filter.mp p).2⟩)
  have mc : M.card = 6 := b.six
  have wd : W.card = d G X j + d G X k := card_union_of_disjoint (b.nodup e)
  have p := card_union_le (T ∪ ((nb G X i ∪ W) \ D)) N
  rw [n] at r
  rw [n,card_sdiff_of_subset sa] at p
  have q := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_erase_of_mem lW] at q
  have w : 0 < W.card := card_pos.mpr ⟨l,lW⟩
  have h := card_le_card sa
  change d G M j + d G M k + 1 ≤ _
  omega
end SixRoots.Pivot
#print axioms SixRoots.Pivot.three
#print axioms SixRoots.Pivot.Base.triple
