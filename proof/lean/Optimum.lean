-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Bridge
/-!
Jeremy Lawrence's six-reference investigation. Corrections to neighborhood rules
at an optimum. The side containing a pivot is X, its opposite is Y.
-/
namespace SixRoots.Pivot
open Finset Greedy Project Side
open scoped Classical
abbrev Graph := SimpleGraph V
variable {G : Graph} {X Y U : S} {k : ℕ}

def Hard (G : Graph) (k : ℕ) : Prop :=
  ∀ R : S, R.card ≤ 6 → ∀ c, Determines G R c → 2*(Seven.beta G+k) < ordered G c

structure Frame (G : Graph) (X Y : S) (k : ℕ) : Prop where
  tf : G.CliqueFree 3
  bad : Hard G k
  dis : Disjoint X Y
  all : X ∪ Y = univ
  opt : inc G X X + inc G Y Y = 2*Seven.beta G

def Free (G : Graph) (U : S) : Prop := ∀ u ∈ U, ∀ v ∈ U, ¬G.Adj u v

noncomputable def d (G : Graph) (X : S) (x : V) := (nb G X x).card
noncomputable def gap (G : Graph) (X Y : S) (x : V) := d G Y x - d G X x

theorem sum_d (G : Graph) (X Y : S) : ∑ x ∈ X, d G Y x = inc G X Y :=
  (asCards G X Y).symm

theorem Frame.rev (f : Frame G X Y k) : Frame G Y X k :=
  ⟨f.tf,f.bad,f.dis.symm,(union_comm _ _).trans f.all,(Nat.add_comm _ _).trans f.opt⟩

theorem Frame.size (f : Frame G X Y k) : X.card + Y.card = 25 := by
  rw [← card_union_of_disjoint f.dis,f.all,card_univ,Fintype.card_fin]

theorem Frame.cross (f : Frame G X Y k) :
    G.edgeFinset.card = inc G X Y + Seven.beta G := by
  have h := Greedy.split G f.dis f.all
  rw [f.opt] at h
  omega

theorem Frame.ind (f : Frame G X Y k) (x : V) : Free G (nb G X x) := by
  intro u hu v hv e
  exact f.tf {x,u,v} (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2,e⟩)

theorem Frame.nodup (f : Frame G X Y k) {x z : V} (e : G.Adj x z) :
    Disjoint (nb G X x) (nb G X z) := by
  apply disjoint_left.mpr
  intro u hx hz
  exact f.tf {x,z,u} (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨e,(mem_filter.mp hx).2,(mem_filter.mp hz).2⟩)

theorem exact_loss (G : Graph) (c : V → Bool) : ordered G c = 2*Seven.loss G c := by
  have e : part G c true = Seven.monoGraph G c := by
    ext i j
    simp [part,Seven.monoGraph]
  rw [(conversion G c).1,e]
  rfl

theorem Frame.partition (f : Frame G X Y k) (s : U ⊆ X) :
    Disjoint (X \ U) (Y ∪ U) ∧ X \ U ∪ (Y ∪ U) = univ := by
  refine ⟨disjoint_union_right.mpr ⟨f.dis.mono_left sdiff_subset,
    disjoint_left.mpr fun _ h e => (mem_sdiff.mp h).2 e⟩,?_⟩
  rw [union_comm Y U,← union_assoc,sdiff_union_of_subset s,f.all]

theorem Frame.move (f : Frame G X Y k) (s : U ⊆ X) (ind : Free G U) :
    inc G (X \ U) (X \ U) + inc G (Y ∪ U) (Y ∪ U) + 2*inc G U X =
      2*Seven.beta G + 2*inc G U Y := by
  have zero : inc G U U = 0 := by
    apply sum_eq_zero
    intro i hi
    exact sum_eq_zero fun j hj => by simp [ind i hi j hj]
  have du : Disjoint U (X \ U) := disjoint_left.mpr fun _ h e => (mem_sdiff.mp e).2 h
  have a := expand G du
  have b := expand G (f.dis.mono_left s).symm
  have c : inc G U (U ∪ (X \ U)) = inc G U U + inc G U (X \ U) := by
    simp only [inc,sum_union du,sum_add_distrib]
  rw [union_sdiff_of_subset s] at a c
  rw [sym G Y U] at b
  have t := f.opt
  omega

theorem Frame.stable (f : Frame G X Y k) {x : V} (h : x ∈ X) :
    d G X x ≤ d G Y x := by
  have s : ({x} : S) ⊆ X := singleton_subset_iff.mpr h
  have a := f.move s (by simp [Free])
  obtain ⟨p,q⟩ := f.partition s
  let c : V → Bool := fun i => decide (i ∈ Y ∪ ({x} : S))
  have b := losses G p q c (fun i hi => decide_eq_false (disjoint_left.mp p hi))
    (fun i hi => decide_eq_true hi)
  rw [exact_loss] at b
  have g := Seven.beta_le G c
  rw [← sum_d G {x} X,← sum_d G {x} Y,sum_singleton,sum_singleton] at a
  omega

theorem Frame.dg (f : Frame G X Y k) {x : V} (h : x ∈ X) :
    d G X x + gap G X Y x = d G Y x := Nat.add_sub_of_le (f.stable h)

theorem Frame.price (f : Frame G X Y k) (s : U ⊆ X) (ind : Free G U) :
    inc G (X \ U) (X \ U) + inc G (Y ∪ U) (Y ∪ U) =
      2*(Seven.beta G + ∑ i ∈ U, gap G X Y i) := by
  have a := f.move s ind
  have b := sum_congr (s₁:=U) (s₂:=U) rfl fun i hi => f.dg (s hi)
  rw [sum_add_distrib,sum_d,sum_d] at b
  omega

theorem Frame.shift (f : Frame G X Y k) (s : U ⊆ X) (ind : Free G U)
    (zero : ∀ x ∈ U, gap G X Y x = 0) : Frame G (X \ U) (Y ∪ U) k := by
  obtain ⟨a,b⟩ := f.partition s
  exact ⟨f.tf,f.bad,a,b,by rw [f.price s ind,sum_eq_zero zero,add_zero]⟩

end SixRoots.Pivot
#print axioms SixRoots.Pivot.Frame.ind
#print axioms SixRoots.Pivot.Frame.nodup
#print axioms SixRoots.Pivot.Frame.cross
#print axioms SixRoots.Pivot.Frame.move
#print axioms SixRoots.Pivot.Frame.stable
#print axioms SixRoots.Pivot.Frame.price
#print axioms SixRoots.Pivot.Frame.shift
