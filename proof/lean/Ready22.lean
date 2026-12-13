-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Forest
import EdgeStar

namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y L : S}

theorem Case.sevenWeak (f : Case G X Y 3) (sx : X.card = 12)
    {i : V} (hi : i ∈ X) (r : Ready G X Y i) : inc G Y Y ≤ 12 := by
  obtain ⟨U,s,n,ind,h⟩ := f.boundary hi r
  have w : ∀ j ∈ U, d G Y j ≤ 1 := by
    intro j hj
    have c := f.turn.ct3 sx (s hj)
    have t := f.rev.dg (s hj)
    have a := h j hj
    by_contra! ge
    have z (l : V) (hl : l ∈ nb G Y j) : gap G Y X l = 0 := by
      obtain ⟨u,v⟩ := mem_filter.mp hl
      have p := f.rev.smallProduct (s hj) u v (by omega)
      omega
    have b := f.turn.tight3 (show nb G Y j ⊆ Y from filter_subset _ _) (f.rev.ind j) z
    have y := f.size
    change d G Y j + 12 ≤ Y.card at b
    omega
  have l := sum_cap G w
  have o := outsideFree G s ind
  omega

theorem Case.cheapLeaf (f : Case G X Y 3) (sx : X.card = 12) (sy : Y.card = 13)
    {i : V} (hi : i ∈ X) (big : 3 < gap G X Y i) : d G X i ≤ 2 := by
  by_contra! ge
  obtain ⟨j,h⟩ := card_pos.mp (show 0 < d G X i by omega)
  obtain ⟨a,e⟩ := mem_filter.mp h
  have t := f.smallProduct hi a e (by omega)
  have u := f.strict3 sx a
  have w := f.dg hi
  omega

theorem Case.noTwo (f : Case G X Y 3) (sx : X.card = 12) (sy : Y.card = 13)
    (cap : ∀ i ∈ X, d G Y i ≤ 6)
    (sep : ∀ i ∈ X, ∀ j ∈ X, G.Adj i j → 3 < gap G X Y i ∨ 3 < gap G X Y j)
    {i : V} (hi : i ∈ X) : gap G X Y i ≠ 2 := by
  intro z
  let J := nb G X i
  have a : J ⊆ X := filter_subset _ _
  have b : i ∉ J := fun h => G.loopless.irrefl i (mem_filter.mp h).2
  have c : d G Y i = J.card + 2 := (f.dg hi).symm.trans (by rw [z]; rfl)
  have leaf (j : V) (hj : j ∈ J) : d G Y j ≤ 5 := by
    obtain ⟨v,e⟩ := mem_filter.mp hj
    have w := sep _ hi _ v e
    have h := f.smallProduct v hi e.symm (by omega)
    omega
  have t := sum_cap G leaf
  have sub : J ⊆ X.erase i := subset_erase.mpr ⟨a,b⟩
  have u := sum_cap G (X:=(X.erase i) \ J) (m:=6)
    (fun j hj => cap j (mem_erase.mp (mem_sdiff.mp hj).1).2)
  rw [card_sdiff_of_subset sub,card_erase_of_mem hi,sx] at u
  have m : inc G X Y = d G Y i + inc G (X.erase i) Y := by
    rw [← sum_d,← sum_d,← add_sum_erase _ _ hi]
  rw [pieces G Y sub] at m
  have n := card_le_card sub
  rw [card_erase_of_mem hi,sx] at n
  have r := f.high
  omega

theorem Case.ready_three_false (f : Case G X Y 3) (sx : X.card = 12) (sy : Y.card = 13)
    (low : 19 ≤ Seven.beta G) (r : ∃ i ∈ Y, Ready G Y X i) : False := by
  obtain ⟨i,hi,pi⟩ := r
  obtain ⟨L,s,l,u,v⟩ := f.rev.boundary hi pi
  have few : inc G X X ≤ 24 := by
    have a := outsideFree G s u
    have b := sum_cap G (m:=2) (X:=L) fun j h => f.cheapLeaf sx sy (s h) (v j h)
    omega
  have sep (x : V) (a : x ∈ X) (y : V) (b : y ∈ X) (e : G.Adj x y) :
      3 < gap G X Y x ∨ 3 < gap G X Y y := by
    by_cases z : x ∈ L
    · exact Or.inl (v _ z)
    exact Or.inr (v y (of_not_not fun p => u x (mem_sdiff.mpr ⟨a,z⟩) y (mem_sdiff.mpr ⟨b,p⟩) e))
  have cap (x : V) (a : x ∈ X) : d G Y x ≤ 6 := by
    by_cases h : d G X x = 0
    · by_contra! large
      have t := f.limit a
      have g := f.dg a
      have z := f.sevenWeak sx a (by
        refine ⟨by omega,fun j hj => ?_⟩
        have w : 0 < d G X x := card_pos.mpr ⟨j,hj⟩
        omega)
      have k' := f.opt
      omega
    obtain ⟨y,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨b,e⟩ := mem_filter.mp m
    have j := f.dg a
    have g := f.cap11 x
    have t := sep x a y b e
    have w := f.adjacent a b e
    rcases t with t|t
    · have := f.smallProduct a b e (by omega)
      have q := f.strict3 sx b
      omega
    omega
  have nt (x : V) (hx : x ∈ X) := f.noTwo sx sy cap sep hx
  let C := X.filter fun x => gap G X Y x = 1
  have sc : C ⊆ X := filter_subset _ _
  have free : Free G C := by
    intro x a y b e
    have w := sep x (sc a) y (sc b) e
    have z : gap G X Y x = 1 := (mem_filter.mp a).2
    have t : gap G X Y y = 1 := (mem_filter.mp b).2
    omega
  have cnt : (∑ i ∈ C, gap G X Y i) = C.card := by
    rw [sum_congr rfl (show ∀ i ∈ C, gap G X Y i = 1 from fun i h => (mem_filter.mp h).2)]
    simp
  have a := sum_congr (s₁:=C) (s₂:=C) rfl fun x hx => f.dg (sc hx)
  rw [sum_add_distrib,sum_d,sum_d,cnt] at a
  have b := insideFree G sc free
  have w := sum_cap G (X:=X \ C) (m:=6) fun x h => cap x (mem_sdiff.mp h).1
  rw [card_sdiff_of_subset sc,sx] at w
  have many := f.high
  rw [pieces G Y sc] at many
  have cc := card_le_card sc
  have c1 : C.card ≤ 3 := by omega
  have touch (x : V) (h : x ∈ X \ C) : nb G X x ⊆ C := by
    intro y hy
    obtain ⟨ax,nx⟩ := mem_sdiff.mp h
    obtain ⟨ay,e⟩ := mem_filter.mp hy
    have j := sep x ax y ay e
    have q := f.adjacent ax ay e
    have ix : gap G X Y x ≠ 1 := fun eq => nx (mem_filter.mpr ⟨ax,eq⟩)
    have r := f.strict3 sx ax
    have p := f.strict3 sx ay
    have t := nt x ax
    have u := nt y ay
    exact mem_filter.mpr ⟨ay,by omega⟩
  have c := card_sdiff_of_subset sc
  have b' := sum_cap G (X:=C) (m:=6) fun y h => cap y (sc h)
  have h := f.capacity sy free (by omega) sdiff_subset touch (fun _ p => f.turn.ct3 sx p)
    (fun x p => cap x (mem_sdiff.mp p).1) (by omega)
  omega
end SixRoots.Pivot
#print axioms SixRoots.Pivot.Case.sevenWeak
#print axioms SixRoots.Pivot.Case.cheapLeaf
#print axioms SixRoots.Pivot.Case.noTwo
#print axioms SixRoots.Pivot.Case.ready_three_false
