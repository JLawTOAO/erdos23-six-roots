-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import EdgeFive
/-!
An exceptional row in a fourteen versus eleven split has exactly four
internal neighbors, each of gap one. At least two of those neighbors
are also exceptional, and some exceptional vertex has at least three.
-/
namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y U : S}

theorem Case.fiveReserve (f : Case G X Y 2) (sz : Y.card = 11) (sub : U ⊆ X) :
    U.card * 5 + inc G X Y ≤ 70 + inc G U Y := by
  have a := f.size
  have b := pieces G Y sub
  have c := sum_cap G (X:=X \ U) (fun _ h => f.five2 sz (mem_sdiff.mp h).1)
  rw [card_sdiff_of_subset sub] at c
  have s := card_le_card sub
  omega

theorem Case.fiveCommon (f : Case G X Y 2) (sz : Y.card = 11) (sub : U ⊆ X) :
    U.card ≤ (U.filter (fun x => d G Y x = 5)).card + 2 := by
  have bound : ∀ i ∈ U, d G Y i ≤ 4 + (if d G Y i = 5 then 1 else 0) := by
    intro i h
    have a := f.five2 sz (sub h)
    split <;> omega
  have n := sum_le_sum bound
  rw [sum_d,sum_add_distrib,sum_const,smul_eq_mul,sum_boole,Nat.cast_id] at n
  have t := f.fiveReserve sz sub
  have h := f.high
  omega

def OddFive (G : Graph) (X Y : S) (i : V) : Prop :=
  d G Y i = 5 ∧ 0 < gap G X Y i ∧ ¬Ready G X Y i

noncomputable def oddRows (G : Graph) (X Y : S) : S := X.filter (OddFive G X Y)

theorem Case.oddShape (f : Case G X Y 2) (sz : Y.card = 11) {i : V}
    (row : i ∈ oddRows G X Y) :
    gap G X Y i = 1 ∧ d G X i = 4 ∧ (∀ z ∈ nb G X i, gap G X Y z = 1) := by
  obtain ⟨hi,five,pos,no⟩ := mem_filter.mp row
  obtain ⟨x,v,big⟩ : ∃ x ∈ nb G X i, 0 < gap G X Y x := by
    by_contra! h
    exact no ⟨by omega,fun z a => Nat.eq_zero_of_le_zero (h z a)⟩
  have one : gap G X Y i = 1 := by
    by_contra! ne
    have a := f.smallProduct hi (mem_filter.mp v).1 (mem_filter.mp v).2 (by omega)
    omega
  have four : d G X i = 4 := by have := f.dg hi; omega
  refine ⟨one,four,?_⟩
  have nz (z : V) (h : z ∈ nb G X i) : 0 < gap G X Y z := by
    by_contra! n
    have ne : x ≠ z := by intro eq; subst z; omega
    have a := f.raised2 sz hi pos h (by omega) v ne
    omega
  let T := (nb G X i).filter fun z => d G Y z = 5
  have small (z : V) (h : z ∈ T) : gap G X Y z ≤ 1 := by
    obtain ⟨a,w⟩ := mem_filter.mp h
    obtain ⟨u,e⟩ := mem_filter.mp a
    by_contra! high
    have t := f.smallProduct u hi e.symm (by omega)
    omega
  have many : 2 ≤ T.card := by
    have w := f.fiveCommon sz (show nb G X i ⊆ X from filter_subset _ _)
    change d G X i ≤ T.card + 2 at w
    omega
  obtain ⟨U,_,s,n⟩ := exists_subsuperset_card_eq (empty_subset T)
    (by simp : (∅ : S).card ≤ 2) many
  have cheap := sum_le_sum (s:=U) fun z a => small z (s a)
  rw [sum_const,smul_eq_mul,n] at cheap
  intro z hz
  have up := nz z hz
  by_contra! ne
  obtain ⟨u,e⟩ := mem_filter.mp hz
  have sub : U ⊆ (nb G X i).erase z := by
    intro w hw
    have v' := small w (s hw)
    exact mem_erase.mpr ⟨by intro eq; subst w; omega,(mem_filter.mp (s hw)).1⟩
  have r := f.pair hi u e sub cheap
  omega

theorem Case.oddFollow (f : Case G X Y 2) (sz : Y.card = 11) {i j : V}
    (row : i ∈ oddRows G X Y) (h : j ∈ nb G X i) (c : d G Y j = 5) :
    j ∈ oddRows G X Y := by
  have a := f.oddShape sz row
  have b := a.2.2 j h
  obtain ⟨u,e⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨u,c,by omega,?_⟩
  intro r
  have t := r.2 i (mem_filter.mpr ⟨(mem_filter.mp row).1,e.symm⟩)
  omega

theorem Case.oddTwo (f : Case G X Y 2) (sz : Y.card = 11) {i : V}
    (row : i ∈ oddRows G X Y) : 2 ≤ d G (oddRows G X Y) i := by
  let T := (nb G X i).filter fun z => d G Y z = 5
  have s : T ⊆ nb G (oddRows G X Y) i := by
    intro z hz
    obtain ⟨u,v⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨f.oddFollow sz row u v,(mem_filter.mp u).2⟩
  have w := f.fiveCommon sz (show nb G X i ⊆ X from filter_subset _ _)
  change d G X i ≤ T.card + 2 at w
  have a := f.oddShape sz row
  exact (show 2 ≤ T.card by omega).trans (card_le_card s)

theorem Case.oddThree (f : Case G X Y 2) (sz : Y.card = 11)
    (ne : (oddRows G X Y).Nonempty) :
    ∃ i ∈ oddRows G X Y, 3 ≤ d G (oddRows G X Y) i := by
  let F := oddRows G X Y
  let L := X.filter (fun z => d G Y z < 5 ∧ gap G X Y z = 1)
  have sf : F ⊆ X := filter_subset _ _
  have many : 4 ≤ F.card := by
    obtain ⟨i,hi⟩ := ne
    have a : 2 ≤ d G F i := f.oddTwo sz hi
    obtain ⟨j,r⟩ := card_pos.mp (show 0 < d G F i by omega)
    obtain ⟨hj,e⟩ := mem_filter.mp r
    have b : 2 ≤ d G F j := f.oddTwo sz hj
    have p : Disjoint (nb G F i) (nb G F j) :=
      (f.nodup e).mono (filter_subset_filter _ sf) (filter_subset_filter _ sf)
    have m := card_le_card (show nb G F i ∪ nb G F j ⊆ F from union_subset
      (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint p] at m
    unfold d at a b
    omega
  have tiny : L.card ≤ 2 := by
    have low := f.fiveReserve sz (show L ⊆ X from filter_subset _ _)
    have bound := sum_cap G (X:=L) (Y:=Y) (m:=4) fun x h =>
      Nat.le_of_lt_succ (mem_filter.mp h).2.1
    have a := f.high
    omega
  have small (z : V) (h : z ∈ L) : d G F z ≤ 3 := by
    obtain ⟨u,v,w⟩ := mem_filter.mp h
    have t := f.dg u
    have s : d G F z ≤ d G X z := card_le_card (filter_subset_filter _ sf)
    omega
  by_contra! no
  have big (i : V) (h : i ∈ F) : 2 ≤ d G L i := by
    have w := f.oddShape sz h
    have sub : nb G X i ⊆ nb G F i ∪ nb G L i := by
      intro j v
      obtain ⟨u,e⟩ := mem_filter.mp v
      by_cases b : d G Y j = 5
      · exact mem_union_left _ (mem_filter.mpr ⟨f.oddFollow sz h v b,e⟩)
      have l := f.five2 sz u
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨u,by omega,w.2.2 j v⟩,e⟩)
    have t : d G X i ≤ d G F i + d G L i :=
      (card_le_card sub).trans (card_union_le _ _)
    have a : d G F i < 3 := no i h
    omega
  have h := sum_floor G big
  have c := sum_cap G small
  rw [sym G L F] at c
  omega

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.fiveReserve
#print axioms SixRoots.Pivot.Case.fiveCommon
#print axioms SixRoots.Pivot.Case.oddShape
#print axioms SixRoots.Pivot.Case.oddFollow
#print axioms SixRoots.Pivot.Case.oddTwo
#print axioms SixRoots.Pivot.Case.oddThree
