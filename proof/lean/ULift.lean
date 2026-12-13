-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UPay
/- ## Adjoining an ordered pair to the five chosen roots -/
namespace U9.Eval
open Local Finset SimpleGraph

def adjoin {n : ℕ} (w : Fin n ↪ V) (x : V) (h : x ∉ univ.map w) : Fin (n+1) ↪ V :=
  Fin.Embedding.snoc w (a := x) (by
    rintro ⟨i, rfl⟩
    exact h (mem_map.mpr ⟨i, mem_univ _, rfl⟩))

lemma adjoin_range {n : ℕ} (w : Fin n ↪ V) (x : V) (h : x ∉ univ.map w) :
    univ.map (adjoin w x h) = insert x (univ.map w) := by
  apply Finset.coe_injective
  rw [coe_map, coe_insert, coe_map, coe_univ, Set.image_univ, coe_univ, Set.image_univ,
    adjoin, Fin.Embedding.coe_snoc, Fin.range_snoc]

def outsidePair (R : S25) (a b : V) := a ∉ R ∧ b ∉ R ∧ a ≠ b

def seven (w : Fin 5 ↪ V) (a b : V) (h : outsidePair (univ.map w) a b) : Fin 7 ↪ V :=
  adjoin (adjoin w a h.1) b (by
    rw [adjoin_range, mem_insert]
    exact fun hi => hi.elim (Ne.symm h.2.2) h.2.1)

lemma seven_range (w : Fin 5 ↪ V) (a b : V) (h : outsidePair (univ.map w) a b) :
    univ.map (seven w a b h) = insert a (insert b (univ.map w)) := by
  rw [seven, adjoin_range, adjoin_range, insert_comm]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma adjoin_links {n : ℕ} (w : Fin n ↪ V) (a : V) (h : a ∉ univ.map w) (x : V) :
    links G (adjoin w a h) x = links G w x + (if G.Adj a x then 2^n else 0) := by
  rw [links, Fin.sum_univ_castSucc, links]
  simp only [adjoin, Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last,
    Fin.val_castSucc, Fin.val_last]

def extra (g h : Bool) := g.toNat + 2*h.toNat

lemma extra_lt (g h : Bool) : extra g h < 4 := by cases g <;> cases h <;> decide

lemma seven_links (w : Fin 5 ↪ V) (a b : V) (h : outsidePair (univ.map w) a b) (x : V) :
    links G (seven w a b h) x =
      links G w x + 32 * extra (decide (G.Adj a x)) (decide (G.Adj b x)) := by
  rw [seven, adjoin_links, adjoin_links, add_assoc]
  congr 1
  by_cases u : G.Adj a x <;> by_cases v : G.Adj b x <;> simp [u,v,extra]

lemma seven_real (w : Fin 5 ↪ V) (a b : V) (h : outsidePair (univ.map w) a b)
    {t : ℕ} (hw : realizes G (rootOf 5 t) w) :
    real7 G (seven w a b h) t (links G w a) (links G w b) (decide (G.Adj a b)).toNat := by
  have H (i j : Fin 5) : G.Adj (w i) (w j) ↔ edgeBit (rootOf 5 t) i.val j.val = true := hw i j
  have split (i : Fin 7) : i = (6 : Fin 7) ∨ i = 5 ∨ ∃ j : Fin 5, i = j.castSucc.castSucc := by
    revert i
    decide +kernel
  have hw₅ : seven w a b h 5 = a := by
    change seven w a b h (Fin.last 5).castSucc = a
    simp only [seven, adjoin, Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last]
  have hw₆ : seven w a b h 6 = b := by
    change seven w a b h (Fin.last 6) = b
    simp only [seven, adjoin, Fin.Embedding.snoc_last]
  have hw₄ (i : Fin 5) : seven w a b h i.castSucc.castSucc = w i := by
    simp only [seven, adjoin, Fin.Embedding.snoc_castSucc]
  intro i j
  rcases split i with rfl | rfl | ⟨i, rfl⟩ <;>
    rcases split j with rfl | rfl | ⟨j, rfl⟩ <;>
    simp [hw₅, hw₆, hw₄, cEdge, links_bit, H, G.adj_comm b a,
      G.adj_comm a (w _), G.adj_comm b (w _)]

end U9.Eval

/- ## Summing seven-root rules over extensions of a fixed set of five roots -/
namespace U9.Eval
open Local Finset SimpleGraph

variable (G : SimpleGraph V) [DecidableRel G.Adj]

instance (R : S25) (a b : V) : Decidable (outsidePair R a b) := by
  unfold outsidePair
  infer_instance

noncomputable def extensionScore (t : ℕ) (w : Fin 5 ↪ V) (a b : V) (S : S25) : ℤ :=
  if h : outsidePair (univ.map w) a b then
    pktScore G (seven w a b h)
      (packet t (links G w a) (links G w b) (decide (G.Adj a b)).toNat) S
  else 0

noncomputable def fullCut (h : ℕ) (w : Fin 5 ↪ V) (S : S25) : ℤ :=
  ∑ p ∈ (S \ univ.map w).offDiag, extensionScore G (tag 5 h) w p.1 p.2 S

lemma cut_sum (tf : G.CliqueFree 3) (hb : ¬SixRoots.Has G 6) (h : ℕ) (w : Fin 5 ↪ V) :
    0 ≤ ∑ S ∈ (univ.powersetCard 9).filter (univ.map w ⊆ ·), fullCut G h w S := by
  let R := univ.map w
  let P := (univ \ R).offDiag
  have hS (S : S25) : (S \ univ.map w).offDiag =
      P.filter (fun p => p.1 ∈ S ∧ p.2 ∈ S) := by
    ext ⟨a,b⟩
    simp only [P, R, mem_filter, mem_offDiag, mem_sdiff, mem_univ, true_and]
    grind
  unfold fullCut
  conv_rhs =>
    arg 2
    ext S
    rw [hS, sum_filter]
  rw [sum_comm]
  refine sum_nonneg fun ⟨a,b⟩ hab => ?_
  obtain ⟨ha,hb',hd⟩ := mem_offDiag.mp hab
  have hp : outsidePair (univ.map w) a b := ⟨(mem_sdiff.mp ha).2, (mem_sdiff.mp hb').2, hd⟩
  have hi : ((univ.powersetCard 9).filter (univ.map w ⊆ ·)).filter
      (fun S => a ∈ S ∧ b ∈ S) = pairSamples (univ.map (seven w a b hp)) := by
    ext S
    simp only [pairSamples, seven_range, mem_filter, insert_subset_iff]
    grind
  dsimp only
  rw [← sum_filter, hi]
  simp only [extensionScore, dif_pos hp]
  exact pkt_nonneg _ tf hb _ _

def rulesAt (t a b e x y u v g : ℕ) : ℤ :=
  cNet (packet t a b e) (x + 32*u) (y + 32*v) g

lemma extension_eq {t : ℕ} (ht : t < 14) (w : Fin 5 ↪ V)
    (hw : realizes G (rootOf 5 t) w) (a b x y : V)
    (hp : outsidePair (univ.map w) a b)
    (hq : outsidePair (insert a (insert b (univ.map w))) x y) :
    extensionScore G t w a b (insert x (insert y (insert a (insert b (univ.map w))))) =
      rulesAt t (links G w a) (links G w b) (decide (G.Adj a b)).toNat
        (links G w x) (links G w y)
        (extra (decide (G.Adj a x)) (decide (G.Adj b x)))
        (extra (decide (G.Adj a y)) (decide (G.Adj b y))) (decide (G.Adj x y)).toNat := by
  rw [← seven_range w a b hp] at hq ⊢
  rw [extensionScore, dif_pos hp,
    pkt_eq G (seven_real G w a b hp hw) ht (links_lt _ _ _) (links_lt _ _ _)
      (bit_lt _) _ _ hq.1 hq.2.1 hq.2.2, seven_links, seven_links, rulesAt]

lemma extension_perm {t : ℕ} (ht : t < 14) (w w' : Fin 5 ↪ V)
    (hw : realizes G (rootOf 5 t) w) (q : Equiv.Perm (Fin 5)) (he : ∀ i, w' i = w (q i))
    (ha : auto (rootOf 5 t) q) (a b x y : V)
    (hp : outsidePair (univ.map w) a b)
    (hq : outsidePair (insert a (insert b (univ.map w))) x y) :
    extensionScore G t w a b (insert x (insert y (insert a (insert b (univ.map w))))) =
      rulesAt t (links G w' a) (links G w' b) (decide (G.Adj a b)).toNat
        (links G w' x) (links G w' y)
        (extra (decide (G.Adj a x)) (decide (G.Adj b x)))
        (extra (decide (G.Adj a y)) (decide (G.Adj b y))) (decide (G.Adj x y)).toNat := by
  rw [extension_eq G ht w hw a b x y hp hq]
  simp only [rulesAt, links_perm G w w' q he]
  exact packet_perm ht ha (links_lt _ _ _) (links_lt _ _ _) (bit_lt _)
    (links_lt _ _ _) (links_lt _ _ _) (extra_lt _ _) (extra_lt _ _) _

end U9.Eval

/- ## The twelve ordered pairs outside five roots -/
namespace U9.Eval
open Finset SimpleGraph Local

def root5Set := univ.filter (fun j : Fin 9 => j.val < 5)

def ordA (i : Fin 12) : Fin 9 := Fin.ofNat 9 (permAt 0x888777666555 i.val)
def ordB (i : Fin 12) : Fin 9 := Fin.ofNat 9 (permAt 0x765865875876 i.val)
def ordX (i : Fin 12) : Fin 9 := Fin.ofNat 9 (permAt 0x556556557667 i.val)
def ordY (i : Fin 12) : Fin 9 := Fin.ofNat 9 (permAt 0x677688788788 i.val)

def ordPair : Fin 12 ↪ Fin 9 × Fin 9 where
  toFun i := (ordA i, ordB i)
  inj' := by
    change ∀ ⦃i j : Fin 12⦄, (ordA i, ordB i) = (ordA j, ordB j) → i = j
    decide +kernel

lemma ordPair_all : (univ \ root5Set).offDiag = univ.map ordPair := by decide +kernel

lemma ordPair_sets (i : Fin 12) :
    ordA i ∉ root5Set ∧ ordB i ∉ root5Set ∧ ordA i ≠ ordB i ∧
    ordX i ∉ insert (ordA i) (insert (ordB i) root5Set) ∧
    ordY i ∉ insert (ordA i) (insert (ordB i) root5Set) ∧ ordX i ≠ ordY i ∧
    (univ : Finset (Fin 9)) = insert (ordX i) (insert (ordY i)
      (insert (ordA i) (insert (ordB i) root5Set))) := by
  revert i
  decide +kernel

lemma ordered_all (w : Fin 9 ↪ V) : (univ.map w \ root5Set.map w).offDiag =
    (univ.map ordPair).map (w.prodMap w) := by
  rw [← Finset.map_sdiff, ← ordPair_all]
  ext ⟨a,b⟩
  rw [mem_offDiag, mem_map, mem_map, mem_map]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩,hne⟩
    exact ⟨(i,j), mem_offDiag.mpr ⟨hi,hj,fun e => hne (congrArg w e)⟩,rfl⟩
  · rintro ⟨⟨i,j⟩,h,he⟩
    obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp h
    change (w i, w j) = (a,b) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨⟨_,hi,rfl⟩,⟨_,hj,rfl⟩,w.injective.ne hne⟩

lemma ordered_sets (w : Fin 9 ↪ V) (i : Fin 12) :
    outsidePair (root5Set.map w) (w (ordA i)) (w (ordB i)) ∧
    outsidePair (insert (w (ordA i)) (insert (w (ordB i)) (root5Set.map w)))
      (w (ordX i)) (w (ordY i)) ∧
    univ.map w = insert (w (ordX i)) (insert (w (ordY i))
      (insert (w (ordA i)) (insert (w (ordB i)) (root5Set.map w)))) := by
  obtain ⟨a,b,c,d,e,f,h⟩ := ordPair_sets i
  rw [← map_insert, ← map_insert, ← map_insert, ← map_insert]
  simp only [outsidePair, mem_map', w.injective.eq_iff, ne_eq]
  exact ⟨⟨a,b,c⟩,⟨d,e,f⟩,congrArg (Finset.map w) h⟩

def evalRule (g : Adj) (t a b x y : ℕ) :=
  rulesAt t (neighbors g 5 a) (neighbors g 5 b) (g a b).toNat
    (neighbors g 5 x) (neighbors g 5 y) (extra (g a x) (g b x)) (extra (g a y) (g b y))
    (g x y).toNat

def scoreCut (g : Adj) := ∑ i : Fin 12, evalRule g (tag 5 (root g 5))
    (ordA i).val (ordB i).val (ordX i).val (ordY i).val

lemma cut_lift (G : SimpleGraph V) [DecidableRel G.Adj] (tf : G.CliqueFree 3) (hb : ¬SixRoots.Has G 6) :
    LiftRoot 5 valid (fun H => scoreCut (ofGraph H)) G := by
  apply ordered_lift G (by decide) (by decide) scoreCut (fullCut G)
  · exact fun h w _ _ => cut_sum G tf hb h w
  intro w e q he ha hc
  have hr : univ.map e = root5Set.map w := by
    have h : firstRoots (by decide : 5 ≤ 9) w = q.toEmbedding.trans e :=
      Function.Embedding.ext he
    rw [root5Set, ← firstRoots_range (by decide : 5 ≤ 9) w, h, ← Finset.map_map, map_univ_equiv]
  have hq : realizes G (rootOf 5 (tag 5 (root (ofGraph (G.comap w)) 5))) e := by
    rw [tag_eq hc]
    intro i j
    obtain ⟨a,rfl⟩ := q.surjective i
    obtain ⟨b,rfl⟩ := q.surjective j
    rw [← he, ← he, ha a b, root_graph G (by decide : 5 ≤ 9) w]
  rw [fullCut, hr, ordered_all w, sum_map, sum_map, scoreCut]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hp,hy,hs⟩ := ordered_sets w i
  rw [← hr] at hp hy hs
  rw [hs, evalRule]
  simp only [← links_neigh G (by decide : 5 ≤ 9) w, ofGraph_adj G w, Fin.ofNat_val_eq_self]
  exact extension_perm G (tag_lt5 hc) e _ hq q he (by rw [tag_eq hc]; exact ha) _ _ _ _ hp hy

end U9.Eval

#print axioms U9.Eval.cut_sum
#print axioms U9.Eval.cut_lift
