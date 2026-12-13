-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Twostar
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y U Z : S} {k : ℕ}

theorem plus (G : Graph) (i : V) (p : Disjoint X Y) :
    d G (X ∪ Y) i = d G X i + d G Y i := by
  unfold d nb
  rw [filter_union,card_union_of_disjoint (p.mono (filter_subset _ _) (filter_subset _ _))]

theorem minus (G : Graph) (i : V) (s : U ⊆ X) :
    d G (X \ U) i + d G U i = d G X i := by
  rw [← plus G i (disjoint_left.mpr fun _ h u => (mem_sdiff.mp h).2 u),
    sdiff_union_of_subset s]

theorem Frame.delta (f : Frame G X Y k) (s : U ⊆ X) (ind : Free G U)
    (zero : ∀ x ∈ U, gap G X Y x = 0) (i : V) (a : i ∈ X \ U) :
    gap G (X \ U) (Y ∪ U) i = gap G X Y i + 2*d G U i := by
  have e := (f.shift s ind zero).dg a
  rw [plus G i (f.dis.mono_left s).symm] at e
  have b := f.dg (mem_sdiff.mp a).1
  have m := minus G i s
  omega

theorem Frame.missCost (f : Frame G X Y k) (s : U ⊆ X) (ind : Free G U)
    (zero : ∀ x ∈ U, gap G X Y x = 0) {y : V} (b : y ∈ Y) :
    gap G (Y ∪ U) (X \ U) y + 2*d G U y = gap G Y X y := by
  have e := (f.shift s ind zero).rev.dg (mem_union_left _ b)
  rw [plus G y (f.dis.mono_left s).symm] at e
  have a := f.rev.dg b
  have m := minus G y s
  omega

def Ready (G : Graph) (X Y : S) (i : V) : Prop :=
  d G Y i + 6 = Y.card ∧ ∀ z ∈ nb G X i, gap G X Y z = 0

theorem Frame.cover (f : Frame G X Y k) {i : V} (hi : i ∈ X)
    (h : Ready G X Y i) {y : V} (hy : y ∈ Y) (e : ¬ G.Adj i y) :
    k + 2*d G (nb G X i) y < gap G Y X y := by
  have sub : nb G X i ⊆ X := filter_subset _ _
  have a : i ∈ X \ nb G X i :=
    mem_sdiff.mpr ⟨hi,fun j => G.loopless.irrefl i (mem_filter.mp j).2⟩
  have g := f.shift sub (f.ind i) h.2
  have j : d G (nb G X i) i = d G X i := by
    simp [d,nb,filter_filter]
  have top : gap G (X \ nb G X i) (Y ∪ nb G X i) i + 6 = (Y ∪ nb G X i).card := by
    rw [f.delta sub (f.ind i) h.2 i a,j,card_union_of_disjoint (f.dis.mono_left sub).symm]
    have r := f.dg hi
    have l := h.1
    change _ = Y.card + d G X i
    omega
  have l := g.missed a top (mem_union_left _ hy) e
  have p := f.missCost sub (f.ind i) h.2 hy
  omega

theorem Frame.outside (f : Frame G X Y k) {i j : V} (e : G.Adj i j) :
    nb G Y j ⊆ Y \ nb G Y i := by
  intro z h
  exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,disjoint_left.mp (f.rev.nodup e).symm h⟩

theorem Frame.cap (f : Frame G X Y k) {i j : V} (e : G.Adj i j) :
    d G Y i + d G Y j ≤ Y.card := by
  unfold d
  rw [← card_union_of_disjoint (f.rev.nodup e)]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem Frame.room (f : Frame G X Y k) {i : V} (hi : i ∈ X) (h : Ready G X Y i)
    (small : X.card ≤ k+10) :
    inc G (nb G X i) Y ≤ 6 := by
  let C := Y \ nb G Y i
  have s : nb G Y i ⊆ Y := filter_subset _ _
  have count : C.card = 6 := by
    unfold C
    rw [card_sdiff_of_subset s]
    have a := h.1
    unfold d at a
    omega
  have eq : inc G (nb G X i) Y = inc G (nb G X i) C := by
    rw [← sum_d,← sum_d]
    apply sum_congr rfl
    intro j v
    have t := f.outside (mem_filter.mp v).2
    have l : nb G C j = nb G Y j := by
      ext y
      exact ⟨fun r => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp r).1).1,(mem_filter.mp r).2⟩,
        fun r => mem_filter.mpr ⟨t r,(mem_filter.mp r).2⟩⟩
    exact (congrArg card l).symm
  rw [eq,sym,← sum_d]
  calc
    _ ≤ ∑ _ ∈ C, 1 := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨a,b⟩ := mem_sdiff.mp hy
      have w := f.cover hi h a (fun e => b (mem_filter.mpr ⟨a,e⟩))
      have m := f.rev.limit a
      omega
    _ = 6 := by simp [count]

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Frame.delta
#print axioms SixRoots.Pivot.Frame.missCost
#print axioms SixRoots.Pivot.Frame.cover
#print axioms SixRoots.Pivot.Frame.outside
#print axioms SixRoots.Pivot.Frame.cap
#print axioms SixRoots.Pivot.Frame.room
