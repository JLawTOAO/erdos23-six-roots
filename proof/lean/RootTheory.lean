-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import RootsScore
/-! Single-witness definitions independent of any certificate coefficients. -/
namespace SixRoots
open Finset
open scoped Classical
abbrev V := Fin 25
abbrev S := Finset V

noncomputable def ordered (G : SimpleGraph V) (c : V → Bool) : ℕ :=
  ∑ i, ∑ j, if G.Adj i j ∧ c i = c j then 1 else 0

def Determines (G : SimpleGraph V) (T : S) (c : V → Bool) : Prop :=
  ∀ x ∉ T, ∀ y ∉ T, (∀ z ∈ T, G.Adj x z ↔ G.Adj y z) → c x = c y

def Useful (G : SimpleGraph V) (T : S) : Prop :=
  ∃ c : V → Bool, ordered G c ≤ 50 ∧ Determines G T c

def Has (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ T : S, T.card = k ∧ Useful G T

def ByMap (G : SimpleGraph V) (k : ℕ) (c : V → Bool) : Prop :=
  ∃ p : Fin k → V, Function.Injective p ∧
    ∀ u v, u ∉ Set.range p → v ∉ Set.range p →
      (∀ i, G.Adj (p i) u ↔ G.Adj (p i) v) → c u = c v

variable {G : SimpleGraph V} {T U : S} {c : V → Bool} {k l : ℕ}

theorem Determines.mono (h : Determines G T c) (sub : T ⊆ U) : Determines G U c :=
  fun x hx y hy eq => h x (fun a => hx (sub a)) y (fun a => hy (sub a))
    (fun z hz => eq z (sub hz))

theorem Useful.mono (h : Useful G T) (sub : T ⊆ U) : Useful G U := by
  obtain ⟨f,hf,hm⟩ := h
  exact ⟨f,hf,hm.mono sub⟩

theorem Has.mono (h : Has G k) (hkl : k ≤ l) (hl : l ≤ 25) : Has G l := by
  obtain ⟨T,ht,hu⟩ := h
  obtain ⟨U,hsub,_,hU⟩ := exists_subsuperset_card_eq (subset_univ T) (by omega : T.card ≤ l)
    (by simpa [V] using hl : l ≤ (univ : S).card)
  exact ⟨U,hU,hu.mono hsub⟩

theorem map_iff : ByMap G k c ↔ ∃ T : S, T.card = k ∧ Determines G T c := by
  constructor
  · rintro ⟨p,hp,h⟩
    refine ⟨univ.image p, by rw [card_image_of_injective _ hp, card_univ, Fintype.card_fin], ?_⟩
    intro x hx y hy he
    exact h x y (fun ⟨i,hi⟩ => hx (mem_image.mpr ⟨i,mem_univ _,hi⟩))
      (fun ⟨i,hi⟩ => hy (mem_image.mpr ⟨i,mem_univ _,hi⟩))
      (fun i => by rw [G.adj_comm (p i) x, G.adj_comm (p i) y]
                   exact he _ (mem_image_of_mem p (mem_univ i)))
  · rintro ⟨T,ht,h⟩
    let e : Fin k ≃ ↥T := (Fintype.equivFinOfCardEq (by simpa using ht : Fintype.card ↥T = k)).symm
    let p (i : Fin k) : V := e i
    have hit (z : V) (hz : z ∈ T) : z ∈ Set.range p := by
      refine ⟨e.symm ⟨z,hz⟩, ?_⟩
      simp [p]
    refine ⟨p, fun _ _ he => e.injective (Subtype.ext he), ?_⟩
    intro x y hx hy he
    apply h x (fun hz => hx (hit x hz)) y (fun hz => hy (hit y hz))
    intro z hz
    obtain ⟨i,rfl⟩ := hit z hz
    rw [G.adj_comm x, G.adj_comm y]
    exact he i

theorem has_iff : Has G k ↔ ∃ c, ByMap G k c ∧ ordered G c ≤ 50 := by
  constructor
  · rintro ⟨T,hT,f,hf,hm⟩
    exact ⟨f,map_iff.mpr ⟨T,hT,hm⟩,hf⟩
  · rintro ⟨f,hp,hf⟩
    obtain ⟨T,hT,hm⟩ := map_iff.mp hp
    exact ⟨T,hT,f,hf,hm⟩

theorem cast_ordered (G : SimpleGraph V) (c : V → Bool) :
    (ordered G c : ℤ) = SixDense.loss G c := by
  simp only [ordered, SixDense.loss, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem cert_iff : Has G 6 ↔ ∃ c, SixDense.UsesSix G c ∧ SixDense.loss G c ≤ 50 := by
  rw [has_iff]
  apply exists_congr
  intro f
  rw [← cast_ordered]
  exact and_congr Iff.rfl (by omega)

def part (G : SimpleGraph V) (c : V → Bool) (b : Bool) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ decide (c i = c j) = b
  symm := ⟨fun i j e => ⟨e.1.symm,by simpa only [eq_comm] using e.2⟩⟩
  loopless := ⟨fun i e => G.loopless.irrefl i e.1⟩

theorem conversion (G : SimpleGraph V) (c : V → Bool) :
    ordered G c = 2 * (part G c true).edgeFinset.card ∧
    (part G c false).edgeFinset.card + (part G c true).edgeFinset.card = G.edgeFinset.card := by
  have mono : SixDense.loss G c = SixDense.edges (part G c true) := by
    simp only [SixDense.loss, SixDense.edges, part, decide_eq_true_eq]
  have split : SixDense.edges (part G c false) + SixDense.edges (part G c true) =
      SixDense.edges G := by
    unfold SixDense.edges
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : G.Adj i j <;> by_cases b : c i = c j <;> simp [part,a,b]
  rw [← cast_ordered, SixDense.ordered_edges] at mono
  rw [SixDense.ordered_edges, SixDense.ordered_edges, SixDense.ordered_edges] at split
  omega

end SixRoots
#print axioms SixRoots.cert_iff
