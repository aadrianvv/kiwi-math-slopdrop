import KiwiLean.S0007.GraphRealization
import KiwiLean.S0007.EmbeddedMass
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Exact finite replacement certificate underlying S0007 §3. Given an
embedded two-sided core, every omitted vertex is moved onto the bridge to make
a competing graph of the same order. A scalar edge-budget test is sufficient
to show strict improvement; all electrical bounds are theorems. -/
open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

lemma graph_degreeMass (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (i : V) :
    degreeMass (ofGraph G hG) i=(G.degree i:ℝ) := by
  change (∑ j, if G.Adj i j then (1:ℝ) else 0)=_
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp

lemma graph_volume_edges (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    volume (ofGraph G hG)=2*(G.edgeFinset.card:ℝ) := by
  simp only [volume,weightMass,graph_degreeMass]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

abbrev unitPath (m : ℕ) := ofGraph (SimpleGraph.pathGraph (m+1))
  (SimpleGraph.connected_pathGraph_add_one m)

lemma path_volume (m : ℕ) : volume (unitPath m)=2*(m:ℝ) := by
  rw [unitPath,graph_volume_edges]
  have h := (SimpleGraph.isTree_pathGraph_add_one m).card_edgeFinset
  simp only [Fintype.card_fin] at h
  rw [Nat.add_right_cancel h]

lemma path_end_resistance (m : ℕ) : resistance (unitPath m) 0 (Fin.last m)=(m:ℝ) := by
  rw [unitPath,path_resistance]
  simp

/-- Scalar criterion for moving r=m+1 omitted vertices into a corridor.
The candidate and competitor have the same number of vertices. Core sides
can be arbitrary connected graphs; their cliques are only needed later to
establish the scalar inequality for maximizers. -/
theorem winning_corridor_replacement (A : Network V) (B : Network W) (p : V) (q : W) (m : ℕ)
    (G : SimpleGraph ((V⊕W)⊕Fin (m+1))) [DecidableRel G.Adj] (hG : G.Connected)
    (hedge : ∀ i j, (unitJoin A B p q).c i j ≤ (ofGraph G hG).c (.inl i) (.inl j))
    (y : V⊕W) (x : (V⊕W)⊕Fin (m+1)) (z : (V⊕Fin (m+1))⊕W)
    (hbudget :
      let J := unitJoin A B p q
      let C := ofGraph G hG
      let L := leftVertices V W
      let r := (m:ℝ)+1
      r * (massOn (degreeMass J) L*massOn (degreeMass J) Lᶜ-2*randomTarget J y) >
        (Fintype.card ((V⊕W)⊕Fin (m+1)):ℝ)*(volume C-volume J)*(volume J+2*r)) :
    randomTarget (ofGraph G hG) x <
      randomTarget (insertMiddle A B (unitPath m) p q 0 (Fin.last m)) z := by
  let : Nontrivial (V⊕W) := ⟨⟨.inl p,.inr q,by simp⟩⟩
  let J := unitJoin A B p q
  let C := ofGraph G hG
  let L := leftVertices V W
  let M := volume J
  let K := randomTarget J y
  let W₁ := massOn (degreeMass J) L
  let W₂ := massOn (degreeMass J) Lᶜ
  let r := (m:ℝ)+1
  let E := (Fintype.card ((V⊕W)⊕Fin (m+1)):ℝ)*(volume C-M)
  have hi := insert_middle_lower A B (unitPath m) p q 0 (Fin.last m) y z
  dsimp only at hi
  rw [path_end_resistance,path_volume] at hi
  have ha := arbitrary_core_upper (unitJoin A B p q) G hG hedge x y
  change randomTarget C x ≤ K+E at ha
  have hsum : M+2*(m:ℝ)+2=M+2*r := by dsimp [r]; ring
  have hk : 1+(m:ℝ)=r := by dsimp [r]; ring
  change (M*K+(1+(m:ℝ))*W₁*W₂)/(M+2*(m:ℝ)+2) ≤ _ at hi
  rw [hsum,hk] at hi
  have hden : 0 < M+2*r := by
    have hm : 0<M := volume_pos J
    dsimp [r]; positivity
  change E*(M+2*r) < r*(W₁*W₂-2*K) at hbudget
  exact lt_of_le_of_lt ha (lt_of_lt_of_le ((lt_div_iff₀ hden).2 (by nlinarith only [hbudget])) hi)


/-- For graph inputs the preceding argument furnishes an ordinary connected
simple graph on exactly the original number of vertices having larger K. -/
theorem exists_winning_simple_corridor
    (A : Network V) (B : Network W) (p : V) (q : W) (m : ℕ)
    (hA : SimpleUnit A) (hB : SimpleUnit B)
    (G : SimpleGraph ((V⊕W)⊕Fin (m+1))) [DecidableRel G.Adj] (hG : G.Connected)
    (hedge : ∀ i j, (unitJoin A B p q).c i j ≤ (ofGraph G hG).c (.inl i) (.inl j))
    (y : V⊕W) (x : (V⊕W)⊕Fin (m+1))
    (hbudget :
      let J := unitJoin A B p q
      let C := ofGraph G hG
      let L := leftVertices V W
      let r := (m:ℝ)+1
      r * (massOn (degreeMass J) L*massOn (degreeMass J) Lᶜ-2*randomTarget J y) >
        (Fintype.card ((V⊕W)⊕Fin (m+1)):ℝ)*(volume C-volume J)*(volume J+2*r)) :
    Fintype.card ((V⊕W)⊕Fin (m+1))=Fintype.card ((V⊕Fin (m+1))⊕W) ∧
    ∃ (H : SimpleGraph ((V⊕Fin (m+1))⊕W)) (dH : DecidableRel H.Adj) (hH : H.Connected),
      ∀ z, randomTarget (ofGraph G hG) x < randomTarget (@ofGraph _ _ _ H dH hH) z := by
  constructor
  · simp [Fintype.card_sum]; omega
  · obtain ⟨H,dH,hH,he⟩ := inserted_simple_realization A B (unitPath m) p q 0
      (Fin.last m) hA hB (simpleUnit_ofGraph _ _)
    refine ⟨H,dH,hH,fun z ↦ ?_⟩
    rw [he]
    exact winning_corridor_replacement A B p q m G hG hedge y x z hbudget
#print axioms exists_winning_simple_corridor

#print axioms winning_corridor_replacement
end KiwiLean.S0007.Electrical
