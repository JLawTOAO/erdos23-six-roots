-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
import Small
namespace SpecClosure
open Finset
open scoped Classical
abbrev Vertex := Fin 25
noncomputable def count (G : SimpleGraph Vertex) (c : Vertex → Bool) : ℕ :=
  ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then 1 else 0
def allowed (G : SimpleGraph Vertex) (k : ℕ) : Prop :=
  ∃ T : Finset Vertex, T.card = k ∧ ∃ f : Vertex → Bool, count G f ≤ 50 ∧
    ∀ i ∉ T, ∀ j ∉ T, (∀ t ∈ T, G.Adj i t ↔ G.Adj j t) → f i = f j
def universal := ∀ G : SimpleGraph Vertex, G.CliqueFree 3 → allowed G 6
end SpecClosure
