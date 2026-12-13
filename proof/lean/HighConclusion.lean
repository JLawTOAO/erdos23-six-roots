-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Adapted from @JLawTOAO, Left to Solve #201354. See NOTICE.
import HighBounds
/-!
Six references suffice for maximum degree at least twelve on twenty-five vertices.
Local strengthening of Jeremy Lawrence's constructive high-degree result in #201354.
-/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Split11

theorem squareId (G : Graph) (B : Bag) :
    variance G B + 18*edges G B =
      (∑ v ∈ B, d G B v * d G B v) + 20*B.card := by
  have H := sum_congr (s₁:=B) rfl (fun v _ => penId (d G B v))
  simp only [sum_add_distrib,scale,sum_const,nsmul_eq_mul,Nat.cast_id] at H
  change variance G B + 9*vol G B B = _ at H
  rw [sumdeg] at H
  omega

theorem manyExterior {G : Graph} (ht : G.CliqueFree 3) {B : Bag} (he : 26 ≤ edges G B) :
    11 ≤ B.card := by
  by_contra hn
  have point (b : V) :
      d G B b*d G B b + vol G B (row G B b) ≤ 10*d G B b := by
    have hu (v : V) (hv : v ∈ row G B b) : d G B b + d G B v ≤ 10 := by
      have h := across G ht B (mem_filter.mp hv).2
      omega
    have hm := sum_le_sum hu
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at hm
    rw [Nat.mul_comm 10]
    exact hm
  have H := sum_le_sum (s:=B) (fun b _ => point b)
  simp only [sum_add_distrib,squareSum,scale] at H
  have id : (∑ b ∈ B, d G B b) = 2 * edges G B := sumdeg G B
  rw [id] at H
  have := squareId G B
  omega

theorem paletteAverage {G : Graph} {x : V} (ht : G.CliqueFree 3) (bad : ¬ SixRoots.Has G 6)
    (size : (S G x).card=12 ∨ (S G x).card=13) :
    ∃ J ⊆ R G x, ind G J ∧
      6*(26*(R G x).card + ∑ b ∈ R G x, d G (R G x) b * d G (R G x) b) ≤
      6*edges G (R G x) * (R G x).card + (S G x).card * adjustedMerit G x J := by
  let A := S G x
  let B := R G x
  obtain ⟨i,hi,hp⟩ := exists_max_image A
    (fun v => adjustedMerit G x (row G B v)) (card_pos.mp (by
      change 0 < (S G x).card
      omega))
  let J := row G B i
  refine ⟨J,rowSub ..,indRow G ht _ _,?_⟩
  have H := sum_le_sum (s:=B) (failPalette ht bad size)
  dsimp only [B] at H
  simp only [scale,sum_add_distrib,sum_const,nsmul_eq_mul,squareSum] at H
  rw [sum_comm (s:=R G x) (t:=S G x)] at H
  have upper : (∑ v ∈ A, adjustedMerit G x (row G B v)) ≤
      A.card * adjustedMerit G x J := by
    simpa [J] using sum_le_sum hp
  rw [Nat.mul_comm 26,Nat.mul_comm (6*edges G (R G x))]
  exact H.trans (Nat.add_le_add_left upper _)

theorem highSix (G : Graph) (x : V) (ht : G.CliqueFree 3)
    (hx : 12 ≤ G.degree x) (mx : ∀ v, G.degree v ≤ G.degree x) : SixRoots.Has G 6 := by
  by_contra bad
  have ha : (S G x).card = G.degree x := rfl
  have hc : (R G x).card + (S G x).card = 24 := by
    have h := sep G x (fun _ => 1)
    simp at h
    omega
  obtain ⟨he,single⟩ := failExterior (x:=x) ht bad
  have hm := manyExterior ht he
  have size : (S G x).card=12 ∨ (S G x).card=13 := by omega
  obtain ⟨J,sub,hi,hj⟩ := paletteAverage ht bad size
  have hs := squareId G (R G x)
  have hu := adjustedCap sub hi
  have hk := card_le_card sub
  rcases size with hd|hd
  · have hn : (R G x).card=12 := by omega
    rw [hn,hd] at hj hu
    rw [hn] at hs hk
    obtain ⟨lim,sm,big⟩ := capTwelve J.card hk
    have wide : 5 ≤ J.card := by
      by_contra hl
      have := sm (by omega)
      omega
    by_cases hl : edges G (R G x) ≤ 28
    · have eq := exactLow sub hd hl wide single
      apply twelveBound G (R G x) J hn ht sub hi he _ (by omega)
      intro v hv
      have := single v hv
      have := totaldeg G x v
      have := mx v
      omega
    have five : J.card=5 := by
      by_contra ne
      have := big ne
      omega
    have ch := chargeFive ht sub hi hd hn five
    omega
  · have hn : (R G x).card=11 := by omega
    rw [hn,hd] at hj hu
    rw [hn] at hs hk
    have lim := capThirteen J.card hk
    omega
end Split11
end

namespace SixRoots.Pivot
open Finset
open scoped Classical

theorem high_has {G : Graph} (tf : G.CliqueFree 3) {i : V}
    (hi : 12 ≤ d G univ i) : SixRoots.Has G 6 := by
  obtain ⟨x,_,mx⟩ := exists_max_image (univ : S) (fun v => G.degree v) ⟨i,mem_univ i⟩
  have h : Side.nb G univ i = G.neighborFinset i := by ext; simp [Side.nb]
  have hdeg : d G univ i = G.degree i := by rw [d,h]; rfl
  exact Split11.highSix G x tf ((hi.trans hdeg.le).trans (mx i (mem_univ i)))
    (fun v => mx v (mem_univ v))

end SixRoots.Pivot

#print axioms Split11.squareId
#print axioms Split11.manyExterior
#print axioms Split11.paletteAverage
#print axioms Split11.highSix
#print axioms SixRoots.Pivot.high_has
