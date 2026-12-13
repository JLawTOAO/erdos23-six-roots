-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Pool

namespace SixRoots.Pivot
open Finset Greedy Side
open scoped Classical
variable {G : Graph} {X Y U L : S} {k : ℕ}

/-- A reusable capacity obstruction on a 12 versus 13 split. -/
theorem Frame.capacity (f : Frame G X Y k) (sy : Y.card = 13)
    (ind : Free G L) (allow : (∑ z ∈ L, gap G X Y z) ≤ k)
    (s : U ⊆ X) (touch : ∀ i ∈ U, nb G X i ⊆ L)
    (cap : ∀ y ∈ Y, d G X y ≤ 6)
    (cap' : ∀ i ∈ U, d G Y i ≤ 6)
    (lots : U.card*5 < inc G U Y) :
    inc G U Y ≤ 36 + 2*(U.card-1) := by
  apply f.pool sy ind allow s touch cap
  by_contra! n
  exact not_le_of_gt lots (sum_cap G (fun x h => by have := n x h; have := cap' x h;omega))

theorem Case.shallow (f : Case G X Y 4) (sx : X.card = 12) (sy : Y.card = 13)
    {i : V} (a : i ∈ X) (b : 4 < gap G X Y i) : d G X i ≤ 1 := by
  by_contra! n
  obtain ⟨j,h⟩ := card_pos.mp (show 0 < d G X i by omega)
  obtain ⟨u,v⟩ := mem_filter.mp h
  have q := f.smallProduct a u v (by omega)
  have r := f.strict sx u
  have t := f.dg a
  omega

theorem Case.noSeven (f : Case G X Y 4) (sx : X.card = 12) (sy : Y.card = 13)
    (few : inc G X X ≤ 12)
    {i : V} (hi : i ∈ X) (p : d G X i = 0) : d G Y i ≤ 6 := by
  by_contra! large
  have t := f.limit hi
  have g := f.dg hi
  have r : Ready G X Y i := by
    refine ⟨by omega,fun j h => ?_⟩
    have w : 0 < d G X i := card_pos.mpr ⟨j,h⟩
    omega
  obtain ⟨L,s,l,u,v⟩ := f.boundary hi r
  have cap : ∀ x ∈ L, d G Y x ≤ 1 := by
    intro x h
    have a := f.turn.ct (s h) sx.le
    have b := f.rev.dg (s h)
    have c := v _ h
    omega
  have a := outsideFree G s u
  have b := sum_cap G cap
  have c := f.opt
  have d' := sum_cap G (X:=Y) (m:=6) (fun _ h => f.turn.ct h sx.le)
  rw [sym G Y X] at d'
  have e := f.cross
  have w := f.many
  omega

theorem Case.forest (f : Case G X Y 4) (sx : X.card = 12) (sy : Y.card = 13) :
    False := by
  obtain ⟨i,hi,r⟩ := f.turn.largeReady sx
  obtain ⟨L,s,l,u,v⟩ := f.rev.boundary hi r
  have few : inc G X X ≤ 12 := by
    have a := outsideFree G s u
    have b := sum_cap G (m:=1) (X:=L) fun j h => f.shallow sx sy (s h) (v j h)
    omega
  have touch (x : V) (a : x ∈ X) (y : V) (b : y ∈ X) (e : G.Adj x y) :
      (gap G X Y x = 1 ∧ 4 < gap G X Y y) ∨
      (gap G X Y y = 1 ∧ 4 < gap G X Y x) := by
    have h := f.adjacent a b e
    have m := f.strict sx a
    have n := f.strict sx b
    by_cases z : x ∈ L
    · have := v x z
      omega
    have z' : y ∈ L := of_not_not fun p =>
      u x (mem_sdiff.mpr ⟨a,z⟩) y (mem_sdiff.mpr ⟨b,p⟩) e
    have := v y z'
    omega
  have cap (x : V) (a : x ∈ X) : d G Y x ≤ 6 := by
    by_cases h : d G X x = 0
    · exact f.noSeven sx sy few a h
    obtain ⟨y,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨b,e⟩ := mem_filter.mp m
    have j := f.dg a
    have g := f.cap11 x
    have t := touch x a y b e
    have w := f.adjacent a b e
    have k' := f.shallow sx sy a
    rcases t with t|t
    · omega
    have := k' t.2
    omega
  let C := X.filter fun x => gap G X Y x = 1
  have sc : C ⊆ X := filter_subset _ _
  have free : Free G C := by
    intro x a y b e
    have w := touch x (sc a) y (sc b) e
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
  have c1 : C.card ≤ 1 := by omega
  have t (x : V) (h : x ∈ X \ C) : nb G X x ⊆ C := by
    intro y hy
    obtain ⟨ax,nx⟩ := mem_sdiff.mp h
    obtain ⟨ay,e⟩ := mem_filter.mp hy
    have j := touch x ax y ay e
    exact mem_filter.mpr ⟨ay,(j.resolve_left fun p => nx (mem_filter.mpr ⟨ax,p.1⟩)).1⟩
  have c := card_sdiff_of_subset sc
  have h := f.capacity sy free (by omega) sdiff_subset t (fun _ p => f.turn.ct p sx.le)
    (fun x p => cap x (mem_sdiff.mp p).1) (by omega)
  omega

theorem Case.four_false (f : Case G X Y 4) : False := by
  have a := f.balanced
  have b := f.size
  rcases (show Y.card = 12 ∨ Y.card = 13 by omega) with h|h
  · exact f.turn.forest h (by omega)
  · exact f.forest (by omega) h

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Frame.capacity
#print axioms SixRoots.Pivot.Case.shallow
#print axioms SixRoots.Pivot.Case.noSeven
#print axioms SixRoots.Pivot.Case.forest
#print axioms SixRoots.Pivot.Case.four_false
