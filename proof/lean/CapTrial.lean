-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Balance23
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y U : S} {i j : V}

/-- The cap is on the 13-side. The other side has six misses. The pivot
need not be pure. We keep its tied neighbors incorrect throughout. -/
structure Base (G : Graph) (X Y : S) (i : V) : Prop extends Case G X Y 2 where
  bad6 : ¬ Has G 6
  beta : Seven.beta G = 23
  sz : Y.card = 12
  inside : i ∈ X
  ready : Ready G X Y i

noncomputable def miss (G : Graph) (Y : S) (i : V) := Y \ nb G Y i
noncomputable def low (G : Graph) (X Y : S) := X.filter (fun j => gap G X Y j ≤ 2)

theorem Base.order (b : Base G X Y i) : X.card = 13 := by have := b.size;have := b.sz;omega

theorem Base.rise (b : Base G X Y i) : 5 ≤ gap G X Y i := by
  have a := b.tight2 b.bad6 b.beta (show nb G X i ⊆ X from filter_subset _ _)
    (b.ind i) b.ready.2
  change d G X i + 12 ≤ X.card at a
  have h := b.order
  have d' := b.dg b.inside
  have q := b.ready.1
  have := b.sz
  omega

theorem Base.six (b : Base G X Y i) : (miss G Y i).card = 6 := by
  have m := b.ready.1
  unfold d at m
  unfold miss
  rw [card_sdiff_of_subset (show nb G Y i ⊆ Y from filter_subset _ _)]
  omega

theorem Base.safe (b : Base G X Y i) {z l : V} (hz : z ∈ nb G X i)
    (hl : l ∈ low G X Y) : ¬G.Adj z l := by
  intro e
  obtain ⟨a,v⟩ := mem_filter.mp hl
  obtain ⟨u,w⟩ := mem_filter.mp hz
  have r := b.rise
  have ne : l ≠ i := by intro q; subst l;omega
  have k := b.pair u b.inside w.symm
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨a,e⟩⟩))
    (by simpa using v)
  rw [card_singleton,b.sz] at k
  omega

theorem Base.unionLow (b : Base G X Y i) (s : U ⊆ low G X Y)
    (ind : Free G U) (cheap : (∑ u ∈ U, gap G X Y u) ≤ 2) :
    Free G (nb G X i ∪ U) ∧ (∑ u ∈ nb G X i ∪ U, gap G X Y u) ≤ 2 := by
  constructor
  · intro x hx y hy e
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with c|c
    · exact b.ind i x a y c e
    · exact b.safe a (s c) e
    · exact b.safe c (s a) e.symm
    · exact ind x a y c e
  · have t : (∑ x ∈ nb G X i ∪ U, gap G X Y x) + (∑ x ∈ nb G X i ∩ U, gap G X Y x) =
        (∑ x ∈ nb G X i, gap G X Y x) + ∑ x ∈ U, gap G X Y x := sum_union_inter
    rw [sum_eq_zero b.ready.2] at t
    omega

theorem Base.double (b : Base G X Y i) (hj : j ∈ X)
    (h : U ⊆ nb G X j) (s : U ⊆ low G X Y) (ind : Free G U)
    (cheap : (∑ u ∈ U, gap G X Y u) ≤ 2) :
    d G (miss G Y i) j + U.card ≤ d G X j + 1 := by
  let R : S := {i,j}
  let D := nb G X i ∪ U
  let W := nb G X i ∪ nb G X j
  let M := Y \ (nb G Y i ∪ nb G Y j)
  have a : R ⊆ X := by simp [R,insert_subset_iff,b.inside,hj]
  have dx : D ⊆ X := union_subset (filter_subset _ _) (h.trans (filter_subset _ _))
  obtain ⟨u,v⟩ := b.unionLow s ind cheap
  have r : 7 ≤ (R ∪ (W \ D) ∪ M).card := b.fixX a (two G X i j) (two G Y i j)
    dx u v (union_subset_union (Subset.refl _) h)
  have w : W \ D ⊆ nb G X j \ U := by
    intro x hx
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_union.mp m).resolve_left fun t => n (mem_union_left _ t),
      fun t => n (mem_union_right _ t)⟩
  have q := card_le_card w
  rw [card_sdiff_of_subset h] at q
  have sc : nb G Y i ∪ nb G Y j ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
  have m : M.card = 6 - d G (miss G Y i) j := by
    unfold M
    rw [card_sdiff_of_subset sc,← diff_d]
    unfold miss
    have t := b.ready.1
    omega
  have sz : d G (miss G Y i) j ≤ 6 := (card_le_card (filter_subset _ _)).trans b.six.le
  have rc : R.card ≤ 2 := by simpa [R] using card_insert_le i ({j} : S)
  have x := card_union_le R (W \ D)
  have y := card_union_le (R ∪ (W \ D)) M
  have z := card_le_card h
  change _ ≤ (nb G X j).card + 1
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Base.rise
#print axioms SixRoots.Pivot.Base.six
#print axioms SixRoots.Pivot.Base.safe
#print axioms SixRoots.Pivot.Base.unionLow
#print axioms SixRoots.Pivot.Base.double
