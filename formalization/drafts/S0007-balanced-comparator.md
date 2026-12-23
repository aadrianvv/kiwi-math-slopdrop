# S0007 balanced lower comparator (unchecked source draft)

For every n≥18, the proposed endpoint constructs a connected simple graph on Fin n with actual random-target value at least n³/54−n²/3 at every starting vertex. This is not a verified theorem or a certificate of global extremality.

````lean
import KiwiLean.S0007.GraphRealization
import KiwiLean.S0007.CorridorRelabel
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! A same-order, explicitly realizable competitor for the first global
stability estimate. The full joined-graph parameter identity is not assumed:
only the cross-resistance gained by inserting the path is needed. -/
namespace KiwiLean.S0007.Electrical
noncomputable section
open Finset KiwiLean.S0001
open scoped BigOperators

private lemma graphDegreeReal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (i : V) :
    degreeMass (ofGraph G hG) i=(G.degree i:ℝ) := by
  change (∑ j, if G.Adj i j then (1:ℝ) else 0)=_
  rw [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]
  simp

private lemma complete_volume_nat (p : ℕ) :
    volume (completeNetwork (Fin (p+1))) = (p+1:ℝ)*p := by
  unfold volume weightMass completeNetwork
  simp_rw [graphDegreeReal,SimpleGraph.complete_graph_degree]
  simp [nsmul_eq_mul]

private abbrev pathNet (q : ℕ) := ofGraph (SimpleGraph.pathGraph (q+1))
  (SimpleGraph.connected_pathGraph_add_one q)

private lemma path_volume_nat (q : ℕ) : volume (pathNet q) = 2*(q:ℝ) := by
  let G := SimpleGraph.pathGraph (q+1)
  have he : G.edgeFinset.card=q := by
    have h := (SimpleGraph.isTree_pathGraph_add_one q).card_edgeFinset
    simpa [G] using Nat.add_right_cancel (by simpa using h :
      (SimpleGraph.pathGraph (q+1)).edgeFinset.card+1=q+1)
  unfold volume weightMass pathNet
  simp_rw [graphDegreeReal]
  exact_mod_cast (G.sum_degrees_eq_twice_card_edges.trans (by rw [he]))

private lemma joined_side_masses {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (A : Network V) (B : Network W) (p : V) (q : W) :
    let J := unitJoin A B p q
    (massOn (degreeMass J) (leftVertices V W)=volume A+1) ∧
    (massOn (degreeMass J) (leftVertices V W)ᶜ=volume B+1) := by
  classical
  constructor <;> unfold massOn weightMass onSet <;> rw [Fintype.sum_sum_type] <;>
    simp [leftVertices,join_unit_degree_left,join_unit_degree_right,Finset.sum_add_distrib,
      Cut.cutDelta,volume,weightMass]

private lemma nonneg_randomTarget {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (A : Network V) (s : V) : 0 ≤ randomTarget A s := by
  rw [kemeny_eq_weighted_resistance]
  exact div_nonneg (div_nonneg (weightSum_nonneg (degreeMass_nonneg A) (degreeMass_nonneg A)
    (resistance_nonneg A)) (by norm_num)) (volume_pos A).le

/-- Two (p+1)-cliques and q+1 internal vertices give a genuine connected
simple graph on the indicated sum type, with an explicit target-walk lower bound. -/
theorem balanced_barbell_network_witness (p q : ℕ) :
    let W := (p+1:ℝ)*p+1
    let r := (q+1:ℝ)
    ∃ (G : SimpleGraph ((Fin (p+1) ⊕ Fin (q+1)) ⊕ Fin (p+1)))
      (dG : DecidableRel G.Adj) (hG : G.Connected), ∀ s,
      r*W^2/(2*(W+r)) ≤ randomTarget (@ofGraph _ _ _ G dG hG) s := by
  let A := completeNetwork (Fin (p+1))
  let P := pathNet q
  let J := unitJoin A A 0 0
  let C := insertMiddle A A P 0 0 0 (Fin.last q)
  have sa : SimpleUnit A := simpleUnit_ofGraph _ _
  have sp : SimpleUnit P := simpleUnit_ofGraph _ _
  obtain ⟨G,dG,hG,eG⟩ := inserted_simple_realization A A P 0 0 0 (Fin.last q) sa sa sp
  refine ⟨G,dG,hG,fun s ↦ ?_⟩
  rw [eG]
  let : Nontrivial (Fin (p+1) ⊕ Fin (p+1)) := ⟨⟨.inl 0,.inr 0,by simp⟩⟩
  have H := insert_middle_lower A A P 0 0 0 (Fin.last q) (.inl 0) s
  have M := joined_side_masses A A 0 0
  have volA : volume A=(p+1:ℝ)*p := complete_volume_nat p
  have volJ : volume J = 2*((p+1:ℝ)*p+1) := by
    unfold J; rw [join_unit_volume,volA]; ring
  have R : resistance P 0 (Fin.last q)=(q:ℝ) := by
    rw [path_resistance]; simp
  have hK := mul_nonneg (volume_pos J).le (nonneg_randomTarget J (.inl 0))
  change (_+_*_*_)/(volume J+volume P+2) ≤ randomTarget C s at H
  rw [R,M.1,M.2,volJ,volA,path_volume_nat] at H
  rw [volJ] at hK
  change _ ≤ randomTarget C s
  apply le_trans _ H
  rw [show 2*((p+1:ℝ)*p+1)+(2*q)+2 = 2*((p+1)*p+1+(q+1)) by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [hK]

/-- v≈n/3, r≥n/3. Dropping the initial unit bridge in the comparison
still gives the sharper finite loss n²/3 for n≥18. -/
private lemma balanced_scalar (n a r : ℝ) (hn : 18≤n)
    (ha : n/3-1 ≤ a) (hr : n/3 ≤ r) (hr' : r ≤ n) :
    n^3/54-n^2/3 ≤ r*(a*(a-1)+1)^2/(2*(a*(a-1)+1+r)) := by
  let W := a*(a-1)+1
  have hw : n^2/9-n ≤ W := by
    have hmul := mul_le_mul ha (sub_le_sub_right ha 1) (by linarith : 0≤n/3-1-1) (by linarith)
    dsimp [W]; nlinarith only [hmul]
  have hwpos : 0<W := by dsimp [W]; nlinarith [sq_nonneg (a-1/2)]
  have hn0 : 0 ≤ n^2/9-2*n := by
    nlinarith only [mul_nonneg (by linarith : 0≤n) (by linarith : 0≤n-18)]
  have h₁ := mul_le_mul hr (by linarith only [hw,hr'] : n^2/9-2*n≤W-r) hn0 (by linarith)
  change _ ≤ r*W^2/(2*(W+r))
  calc _ ≤ r*(W-r)/2 := by nlinarith only [h₁]
       _ ≤ _ := by
         apply (le_div_iff₀ (by linarith : 0<2*(W+r))).mpr
         nlinarith only [mul_nonneg (by linarith : 0≤r) (sq_nonneg r)]

/-- The lower comparison takes place on Fin n itself, not on a mere
unrelated type of the same unproved cardinality. -/
theorem same_order_balanced_comparator (n : ℕ) (hn : 18≤n) :
    ∃ (G : SimpleGraph (Fin n)) (dG : DecidableRel G.Adj) (hG : G.Connected),
      ∀ s, (n:ℝ)^3/54-(n:ℝ)^2/3 ≤ randomTarget (@ofGraph _ _ _ G dG hG) s := by
  classical
  let p := n/3-1
  let q := n-2*(n/3)-1
  let X := (Fin (p+1) ⊕ Fin (q+1)) ⊕ Fin (p+1)
  have eN : Fintype.card X=n := by simp [X,p,q]; omega
  have hN : 1<n := by omega
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hN)
  let : Nontrivial X := ⟨⟨.inl (.inl 0),.inr 0,by simp⟩⟩
  let e : X ≃ Fin n := (Fintype.equivFin X).trans (finCongr eN)
  obtain ⟨G,dG,hG,H⟩ := balanced_barbell_network_witness p q
  letI : DecidableRel G.Adj := dG
  let T := G.comap e.symm
  let iso : T ≃g G := SimpleGraph.Iso.comap e.symm G
  let dT : DecidableRel T.Adj := Classical.decRel _
  letI : DecidableRel T.Adj := dT
  have hT := iso.connected_iff.mpr hG
  refine ⟨T,dT,hT,fun s ↦ ?_⟩
  rw [randomTarget_graphIso T G hT hG iso s (e.symm s)]
  apply le_trans _ (H (e.symm s))
  have floor₁ : n-3≤3*(p+1) := by dsimp [p]; omega
  have floor₂ : n≤3*(q+1) := by dsimp [q]; omega
  have floor₃ : q+1≤n := by dsimp [q]; omega
  have hp0 : n≤3*(p+1)+3 := by omega
  have hr₁ : (n:ℝ)≤3*((p:ℝ)+1)+3 := by exact_mod_cast hp0
  have hr₂ : (n:ℝ)≤3*((q:ℝ)+1) := by exact_mod_cast floor₂
  have hr₃ : (q:ℝ)+1≤n := by exact_mod_cast floor₃
  have hs := balanced_scalar (n:ℝ) ((p:ℝ)+1) ((q:ℝ)+1)
    (by exact_mod_cast hn) (by linarith) (by linarith) hr₃
  simpa only [add_sub_cancel_right] using hs

#print axioms same_order_balanced_comparator
end
end KiwiLean.S0007.Electrical

````
