-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Book
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y U L : S} {k : ℕ}

/-- The outside color is the OR of two pivot bits. Leave all their
internal neighbors in the wrong color if the entire pool pays for it. -/
theorem Frame.unionBound (f : Frame G X Y k) (ind : Free G L)
    (allow : (∑ z ∈ L, gap G X Y z) ≤ k) {i j : V} (hi : i ∈ X) (hj : j ∈ X)
    (a : nb G X i ⊆ L) (b : nb G X j ⊆ L) :
    (nb G Y i ∪ nb G Y j).card + 5 ≤ Y.card := by
  let H := nb G X i ∪ nb G X j
  have sub : H ⊆ L := union_subset a b
  have s : H ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
  have cheap : (∑ z ∈ H, gap G X Y z) ≤ k := (sum_le_sum_of_subset sub).trans allow
  have z := f.fixX (show ({i,j} : S) ⊆ X by simp [insert_subset_iff,hi,hj])
    (two G X i j) (two G Y i j) s (fun x u y v => ind x (sub u) y (sub v)) cheap
    (Subset.refl H)
  have c : nb G Y i ∪ nb G Y j ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
  have m := card_union_le ({i,j} : S) (Y \ (nb G Y i ∪ nb G Y j))
  rw [card_sdiff_of_subset c] at m
  have w := card_insert_le i ({j} : S)
  rw [card_singleton] at w
  change 7 ≤ (({i,j} : S) ∪ (H \ H) ∪ (Y \ _)).card at z
  rw [Finset.sdiff_self,union_empty] at z
  omega

theorem diff_d (G : Graph) (Y : S) (i j : V) :
    d G Y i + d G (Y \ nb G Y i) j = (nb G Y i ∪ nb G Y j).card := by
  have l : nb G (Y \ nb G Y i) j = nb G Y j \ nb G Y i := by
    ext y
    simp only [nb,mem_filter,mem_sdiff]
    exact ⟨fun ⟨⟨x,y⟩,z⟩ => ⟨⟨x,z⟩,y⟩,fun ⟨⟨x,z⟩,y⟩ => ⟨⟨x,y⟩,z⟩⟩
  unfold d
  rw [l,← card_union_of_disjoint (show Disjoint (nb G Y i) (nb G Y j \ nb G Y i) from
    disjoint_left.mpr fun _ h n => (mem_sdiff.mp n).2 h)]
  rw [union_sdiff_self_eq_union]

theorem Frame.pool (f : Frame G X Y k) (sy : Y.card = 13)
    (ind : Free G L) (allow : (∑ z ∈ L, gap G X Y z) ≤ k)
    (s : U ⊆ X) (touch : ∀ i ∈ U, nb G X i ⊆ L)
    (cap : ∀ y ∈ Y, d G X y ≤ 6)
    (hi : ∃ i ∈ U, d G Y i = 6) :
    inc G U Y ≤ 36 + 2*(U.card-1) := by
  obtain ⟨i,h,e⟩ := hi
  let C := nb G Y i
  have sub : C ⊆ Y := filter_subset _ _
  have first : inc G C U ≤ 36 := by
    have t := sum_cap G (m:=6) (X:=C) (Y:=X) (fun y v => cap y (sub v))
    have a := Greedy.mono (G:=G) (Subset.refl C) s
    change d G Y i * 6 ≥ inc G C X at t
    omega
  have second : inc G (U.erase i) (Y \ C) ≤ (U.erase i).card*2 := by
    apply sum_cap
    intro j hj
    have v := (mem_erase.mp hj).2
    have k' := f.unionBound ind allow (s h) (s v) (touch i h) (touch j v)
    rw [← diff_d,e,sy] at k'
    change d G (Y \ nb G Y i) j ≤ 2
    omega
  have zero : d G (Y \ C) i = 0 := by
    have v := diff_d G Y i i
    rw [union_idempotent] at v
    change d G Y i + d G (Y \ C) i = d G Y i at v
    omega
  have split : inc G (Y \ C) U = inc G (U.erase i) (Y \ C) := by
    rw [sym,← sum_d,← sum_d,← add_sum_erase _ _ h,zero,zero_add]
  rw [card_erase_of_mem h] at second
  rw [sym,pieces G U sub,split]
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Frame.unionBound
#print axioms SixRoots.Pivot.diff_d
#print axioms SixRoots.Pivot.Frame.pool
