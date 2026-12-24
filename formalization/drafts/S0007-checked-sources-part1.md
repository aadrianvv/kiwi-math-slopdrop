# S0007 individual emitted source checkpoints (not a complete theorem)

Source objects locally emitted and fresh, full closure review pending.

## KiwiLean/S0007/ActualBestCutCells.lean
SHA-256 c1b81b28f057a6234cebac274367e0244bdc4f4fe54b58b771ef9b20e9fc2e2b

````lean
import KiwiLean.S0007.BestCutCells
import KiwiLean.S0007.HeavyObjective

/-! Stability at an actual pair of heavy-edge fibers of a large graph
whose actual random-walk Kemeny constant attains the comparison level.
No cluster sizes, trees, objective upper bound or best cut are assumed. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- The order-independent certificate used by the true-geodesic argument.
All of the cut and mass assertions concern the *same* edge and fiber labels. -/
def NearmaxCutCertificate (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (q : ℝ) (h : ℕ) : Prop :=
  let Q := (heavyGraph G h).ConnectedComponent
  let f := clusterMap G h
  let a : Q → ℝ := fun i ↦ activeSize G h i
  let W := pushWeight f (fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0)
  let n : ℝ := Fintype.card V
  let s := ∑ i,a i
  let k := ∑ i : Q,(activeFlag G h i:ℝ)
  let M := volume (ofGraph G hc)
  let K := randomTarget (ofGraph G hc) x
  ∃ (T : SimpleGraph Q) (dT : DecidableRel T.Adj),
    letI := dT
    ∃ (e : Sym2 Q) (α β : Q), T.IsTree ∧ e∈T.edgeFinset ∧
      (T.edgeFinset.card:ℝ)+1=n-s+k ∧ 0≤s ∧ s≤n ∧ 0≤k ∧ h*k≤s ∧
      0<M ∧ M≤n^2 ∧
      (∀ i,0≤a i ∧ 0≤W i ∧ W i≤(a i)^2) ∧
      |s-2*n/3|≤13*q^3 ∧ (32/100:ℝ)*n≤T.edgeFinset.card ∧
      (T.edgeFinset.card:ℝ)≤(34/100:ℝ)*n ∧
      (T.edgeFinset.card:ℝ)*(s^2/8)≤n^3/54+q^10/8 ∧ K≤n^3/54+(41/8:ℝ)*q^10 ∧
      clusterActive G h α ∧ clusterActive G h β ∧
      (clusterFiber G h α).card=a α ∧ (clusterFiber G h β).card=a β ∧
      DenseCutPair q n a W M (rootSide T (f x) e) α β

/-- Effective stability at any admissible threshold: the only substantial
hypothesis on `G` is a lower bound for its genuine random-target objective. -/
theorem actual_best_cut_cells_at_scale (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (q : ℝ) (h : ℕ)
    (hq : 10^10≤q) (hn : (Fintype.card V:ℝ)=q^4)
    (hH : q^2≤h) (hH' : (h:ℝ)≤q^2+1)
    (hlower : (Fintype.card V:ℝ)^3/54-(Fintype.card V:ℝ)^2/3≤randomTarget (ofGraph G hc) x) :
    NearmaxCutCertificate G hc x q h := by
  classical
  let Q := (heavyGraph G h).ConnectedComponent
  let f := clusterMap G h
  let a : Q → ℝ := fun i ↦ activeSize G h i
  let W := pushWeight f (fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0)
  let s := ∑ i,a i
  let M := volume (ofGraph G hc)
  have qp : 0<q := by linarith only [hq]
  have np : 0<(Fintype.card V:ℝ) := by rw [hn]; positivity
  have hh : 0<h := by exact_mod_cast ((sq_pos_of_pos qp).trans_le hH)
  obtain ⟨T,dec,hdata⟩ := actual_tree_cut_witness G hc x h hh
  let : DecidableRel T.Adj := dec
  obtain ⟨hTree,hcount,hs,hsn,hk,hks,hM,hMM,hall,hTot,_,hu,hupper⟩ := hdata
  let u := fun e ↦ massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M
  obtain ⟨snear,tl,tu,tB,Kmax,e,he,egap⟩ := explicit_best_cut_with_budget T.edgeFinset u
    hq hn hH hH' hs hsn hk hks hcount hu hlower hupper
  obtain ⟨α,β,hpair⟩ := dense_cells_of_cut_gap a W (rootSide T (f x) e) hq hn
    (fun i ↦ (hall i).1) (fun i ↦ (hall i).2.1) (fun i ↦ (hall i).2.2) hM hTot snear egap
  have phys (i : Q) (hi : 3329*(Fintype.card V:ℝ)/10000≤a i) :
      clusterActive G h i ∧ (clusterFiber G h i).card=a i := by
    have pos : 0<a i := by linarith only [hi,np]
    by_cases act : clusterActive G h i
    · exact ⟨act,by simp [a,activeSize,act]⟩
    · simp [a,activeSize,act] at pos
  obtain ⟨hα,cα⟩ := phys α hpair.left_size_lower
  obtain ⟨hβ,cβ⟩ := phys β hpair.right_size_lower
  exact ⟨T,dec,e,α,β,hTree,he,hcount,hs,hsn,hk,hks,hM,hMM,hall,snear,tl,tu,tB,Kmax,hα,hβ,cα,cβ,hpair⟩

/-- The literal cutoff `n≥10^40` chooses `q=√√n` and `h=⌈√n⌉`.
In particular no choice of scale, finite-family data, or structural
hypothesis is required from the caller. -/
theorem actual_nearmax_best_cut_cells (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (hn : 10^40≤(Fintype.card V:ℝ))
    (hlower : (Fintype.card V:ℝ)^3/54-(Fintype.card V:ℝ)^2/3≤randomTarget (ofGraph G hc) x) :
    NearmaxCutCertificate G hc x (Real.sqrt (Real.sqrt (Fintype.card V))) ⌈Real.sqrt (Fintype.card V:ℝ)⌉₊ := by
  let n : ℝ := Fintype.card V
  let h := Real.sqrt n
  let q := Real.sqrt h
  have np : 0≤n := Nat.cast_nonneg _
  have hp : 0≤h := Real.sqrt_nonneg _
  have qp : 0≤q := Real.sqrt_nonneg _
  have h2 : h^2=n := Real.sq_sqrt np
  have q2 : q^2=h := Real.sq_sqrt hp
  have N : n=q^4 := by calc n=h^2 := h2.symm
                            _=(q^2)^2 := congrArg (·^2) q2.symm
                            _=q^4 := by ring
  have hh : 10^20≤h := by
    apply (sq_le_sq₀ (by norm_num) hp).mp
    calc (10^20:ℝ)^2=10^40 := by norm_num
         _≤n := hn
         _=h^2 := h2.symm
  have hq : 10^10≤q := by
    apply (sq_le_sq₀ (by norm_num) qp).mp
    calc (10^10:ℝ)^2=10^20 := by norm_num
         _≤h := hh
         _=q^2 := q2.symm
  exact actual_best_cut_cells_at_scale G hc x q ⌈h⌉₊ hq N
    (by rw [q2]; exact Nat.le_ceil h) (by rw [q2]; exact (Nat.ceil_lt_add_one hp).le) hlower

#print axioms actual_best_cut_cells_at_scale
#print axioms actual_nearmax_best_cut_cells
end
end KiwiLean.S0007

````

## KiwiLean/S0007/ActualMaxParameters.lean
SHA-256 89fb29023b3a21bcdca62475eab83dfb78cfe7a9371a89c2d017c8b4b77940ea

````lean
import KiwiLean.S0007.BarbellObjective
import KiwiLean.S0007.MaximizerBestCut
import KiwiLean.S0007.CorridorActualIsometry

/-! Passing from the exact graph switch conclusion to the forced integer
orders in the recognized graph itself. The competitors range over the
original vertex type, not a numerically equally large graph class. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- A genuine global maximizer with a realized barbell value beats *every*
parameter triple on its own vertex type, even if the vertex type is not `Fin n`. -/
theorem realized_maximizer_parameters (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (a b I : ℕ) (ha : 0<a) (hb : 0<b)
    (hsize : a+b+I=Fintype.card V) (hn : 1000000≤Fintype.card V)
    (hval : randomTarget (ofGraph G hc) x=objective a b I) (hm : IsGlobalKemenyMaximizer G hc x) :
    a=b ∧ a=(Fintype.card V+1)/3 := by
  classical
  suffices hx : BarbellMax a b I by
    simpa only [hsize] using maximizing_parameters_eventual a b I ha hb (by omega) hx
  intro u v J hu hv hcomp
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  let n := (u+1)+(v+1)+J
  have en : Fintype.card V=n := by dsimp [n]; omega
  let e : V≃Fin n := (Fintype.equivFin V).trans (finCongr en)
  let : Nontrivial (Fin n) := ⟨⟨e (Classical.choose (exists_pair_ne V)),
    e (Classical.choose (Classical.choose_spec (exists_pair_ne V))),
    fun eq ↦ (Classical.choose_spec (Classical.choose_spec (exists_pair_ne V))) (e.injective eq)⟩⟩
  obtain ⟨H,dH,hH,hK⟩ := barbell_parameter_realization u v J
  let : DecidableRel H.Adj := dH
  let T := H.comap e
  let dT : DecidableRel T.Adj := Classical.decRel _
  let : DecidableRel T.Adj := dT
  let iso : T ≃g H := SimpleGraph.Iso.comap e H
  have ht := iso.connected_iff.mpr hH
  calc _ = randomTarget (@ofGraph _ _ _ H dH hH) (e x) := by simpa only [Nat.cast_succ] using (hK (e x)).symm
       _ = randomTarget (@ofGraph _ _ _ T dT ht) x := (randomTarget_graphIso T H ht hH iso x (e x)).symm
       _ ≤ randomTarget (ofGraph G hc) x := hm T dT ht
       _ = _ := hval

/-- The selected spanning bare corridor on the true graph has exactly the
optimal two clique orders, and its Kemeny constant equals the actual
polynomial value for its orders and its number of genuine interior vertices. -/
theorem bare_spanning_maximizer_parameters (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (x : V) (hm : IsGlobalKemenyMaximizer G hG x)
    (hn : 1000000≤Fintype.card V) (A B : Finset V) {s t : V} (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (hU : (A∪corridorInterior p)∪B=univ) (hcov : G=corridorSupportGraph A B p) :
    A.card=B.card ∧ A.card=(Fintype.card V+1)/3 ∧
      A.card+B.card+(m+1)=Fintype.card V ∧
        randomTarget (ofGraph G hG) x=objective (A.card:ℝ) (B.card:ℝ) ((m:ℝ)+1) := by
  classical
  let s' : A := ⟨s,hs⟩
  let t' : B := ⟨t,ht⟩
  let L := (A ⊕ Fin (m+1))⊕B
  let : Nontrivial L := ⟨⟨.inl (.inl s'),.inr t',by simp⟩⟩
  obtain ⟨iso,_,hval⟩ := actual_spanning_barbell_isomorphism hG A B p hs ht hsC htC hmin m hD hU hcov
  have hcard : A.card+B.card+(m+1)=Fintype.card V := by
    have he := Fintype.card_congr iso.toEquiv
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using he
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨s,hs⟩).ne'
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨t,ht⟩).ne'
  obtain ⟨e,_,_,_,ce⟩ := corridor_joined_standard_labels A B s' t' a b m ha hb
  let J := corridorJoined A B s' t' m
  let u : L := .inl (.inl s')
  let S := (Fin (a+1)⊕Fin (m+1))⊕Fin (b+1)
  let : Nontrivial S := ⟨⟨.inl (.inl 0),.inr 0,by simp⟩⟩
  have W := randomTarget_equiv_conductance J (positiveBarbell a b m) e ce u (e u)
  have obj : randomTarget (ofGraph G hG) x=objective (A.card:ℝ) (B.card:ℝ) ((m+1:ℕ):ℝ) := by
    rw [← hval u x]
    refine W.trans ?_
    rw [ha,hb]; simpa only [Nat.cast_succ] using positive_barbell_objective a b m (e u)
  obtain ⟨c,d⟩ := realized_maximizer_parameters G hG x A.card B.card (m+1)
    (Finset.card_pos.mpr ⟨s,hs⟩) (Finset.card_pos.mpr ⟨t,ht⟩) hcard hn obj hm
  exact ⟨c,d,hcard,by simpa only [Nat.cast_succ] using obj⟩

#print axioms bare_spanning_maximizer_parameters
end
end KiwiLean.S0007

````

## KiwiLean/S0007/BalancedComparator.lean
SHA-256 eb6792125f949abac524bbca1c0e0721d021665249584d32952d5eef48c71ee3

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

lemma ofGraph_degreeMass_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (i : V) :
    degreeMass (ofGraph G hG) i=(G.degree i:ℝ) := by
  change (∑ j, if G.Adj i j then (1:ℝ) else 0)=_
  rw [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]
  simp

private lemma complete_volume_nat (p : ℕ) :
    volume (completeNetwork (Fin (p+1))) = (p+1:ℝ)*p := by
  unfold volume weightMass completeNetwork
  simp_rw [ofGraph_degreeMass_nat,SimpleGraph.complete_graph_degree]
  simp [nsmul_eq_mul]

abbrev comparatorPathNetwork (q : ℕ) := ofGraph (SimpleGraph.pathGraph (q+1))
  (SimpleGraph.connected_pathGraph_add_one q)

private lemma path_volume_nat (q : ℕ) : volume (comparatorPathNetwork q) = 2*(q:ℝ) := by
  let G := SimpleGraph.pathGraph (q+1)
  have he : G.edgeFinset.card=q := by
    have h := (SimpleGraph.isTree_pathGraph_add_one q).card_edgeFinset
    simpa [G] using Nat.add_right_cancel (by simpa using h :
      (SimpleGraph.pathGraph (q+1)).edgeFinset.card+1=q+1)
  unfold volume weightMass comparatorPathNetwork
  simp_rw [ofGraph_degreeMass_nat]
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
  let P := comparatorPathNetwork q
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
  let : DecidableRel G.Adj := dG
  let T := G.comap e.symm
  let iso : T ≃g G := SimpleGraph.Iso.comap e.symm G
  let dT : DecidableRel T.Adj := Classical.decRel _
  let : DecidableRel T.Adj := dT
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

## KiwiLean/S0007/BarbellObjective.lean
SHA-256 4e450ae1f18dc019325ba82379177c2fcdfa0cb6c1f2af441a50fb22247737a9

````lean
import KiwiLean.S0007.BalancedComparator
import KiwiLean.S0007.ResistanceFormula
import KiwiLean.S0007.Concentration

/-! Block decomposition of the actual weighted resistance sum on joined
cliques and the path between them. The corridor can have no interior point;
that case uses a single direct edge. -/
namespace KiwiLean.S0007.Electrical
noncomputable section
open Finset KiwiLean.S0001
open scoped BigOperators

private def mixed {S T : Type*} [Fintype S] [Fintype T]
    (d : S→ℝ) (e : T→ℝ) (R : S→T→ℝ) : ℝ := ∑ i, ∑ j, d i*e j*R i j

private lemma split_numerator {S T : Type*} [Fintype S] [Fintype T]
    (d : S⊕T→ℝ) (R : S⊕T→S⊕T→ℝ) (hs : ∀ i j,R i j=R j i) :
    weightedNumerator d R =
      weightedNumerator (fun i ↦ d (.inl i)) (fun i j ↦ R (.inl i) (.inl j)) +
      weightedNumerator (fun i ↦ d (.inr i)) (fun i j ↦ R (.inr i) (.inr j)) +
      mixed (fun i ↦ d (.inl i)) (fun j ↦ d (.inr j)) (fun i j ↦ R (.inl i) (.inr j)) := by
  have swap : (∑j:T,∑i:S,d (.inr j)*d (.inl i)*R (.inr j) (.inl i)) =
      ∑i:S,∑j:T,d (.inl i)*d (.inr j)*R (.inl i) (.inr j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs (.inr j) (.inl i)]
    ring
  unfold weightedNumerator weightSum mixed
  simp only [Fintype.sum_sum_type,Finset.sum_add_distrib,swap]
  ring

private lemma mixed_separable {S T : Type*} [Fintype S] [Fintype T]
    (d : S→ℝ) (e : T→ℝ) (u : S→ℝ) (v : T→ℝ) (c : ℝ) :
    mixed d e (fun i j ↦ u i+v j+c) =
      (∑i,d i*u i)*weightMass e + weightMass d*(∑j,e j*v j) + c*weightMass d*weightMass e := by
  have row (i : S) : (∑j,d i*e j*(u i+v j+c)) =
        d i*u i*(∑j,e j) + d i*(∑j,e j*v j) +(d i*c)*(∑j,e j) := by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold mixed weightMass
  simp_rw [row,Finset.sum_add_distrib]
  simp only [←Finset.sum_mul]
  ring

private lemma joined_clique_degree (p : ℕ) (i : Fin (p+1)) :
    degreeMass (completeNetwork (Fin (p+1))) i + Cut.cutDelta (0:Fin (p+1)) i = cliqueDegree p i := by
  have hd : degreeMass (completeNetwork (Fin (p+1))) i=(p:ℝ) := by
    rw [ofGraph_degreeMass_nat,SimpleGraph.complete_graph_degree]
    simp
  rw [hd]
  by_cases h : i=0 <;> simp [h,Cut.cutDelta,cliqueDegree]

private lemma endpoint_res (p : ℕ) (i : Fin (p+1)) :
    resistance (completeNetwork (Fin (p+1))) i 0 = cliqueTerminalDist p i := by
  rw [complete_resistance]
  simp [cliqueTerminalDist]

private lemma all_clique_res (p : ℕ) (i j : Fin (p+1)) :
    resistance (completeNetwork (Fin (p+1))) i j = cliqueResistance p i j := by
  rw [complete_resistance]; simp [cliqueResistance]

private lemma cross_clique (p b : ℕ) (c : ℝ) :
    mixed (cliqueDegree p) (cliqueDegree b) (fun i j ↦ cliqueTerminalDist p i+cliqueTerminalDist b j+c) =
      fromTerminal (p+1)*mass (b+1)+mass (p+1)*fromTerminal (b+1)+c*mass (p+1)*mass (b+1) := by
  rw [mixed_separable,clique_mass,clique_mass,clique_terminal_sum,clique_terminal_sum]

abbrev directBarbell (p b : ℕ) := unitJoin (completeNetwork (Fin (p+1)))
  (completeNetwork (Fin (b+1))) 0 0

/-- Zero path-interior case, including a direct terminal-to-terminal edge. -/
theorem direct_barbell_objective (p b : ℕ) (s : Fin (p+1) ⊕ Fin (b+1)) :
    randomTarget (directBarbell p b) s=objective (p+1) (b+1) 0 := by
  let J := directBarbell p b
  let : Nontrivial (Fin (p+1)⊕Fin (b+1)) := ⟨⟨.inl 0,.inr 0,by simp⟩⟩
  have dl (i : Fin (p+1)) : degreeMass J (.inl i)=cliqueDegree p i := by
    rw [join_unit_degree_left,joined_clique_degree]
  have dr (j : Fin (b+1)) : degreeMass J (.inr j)=cliqueDegree b j := by
    rw [join_unit_degree_right,joined_clique_degree]
  have rr (i : Fin (p+1)) (j : Fin (b+1)) : resistance J (.inl i) (.inr j)=
      cliqueTerminalDist p i+cliqueTerminalDist b j+1 := by
    rw [join_resistance_cross,endpoint_res,resistance_symm _ 0 j,endpoint_res]; ring
  have al (i j : Fin (p+1)) : resistance J (.inl i) (.inl j)=cliqueResistance p i j := by
    simp only [J,directBarbell,unitJoin,join_resistance_left,all_clique_res]
  have br (i j : Fin (b+1)) : resistance J (.inr i) (.inr j)=cliqueResistance b i j := by
    simp only [J,directBarbell,unitJoin,join_resistance_right,all_clique_res]
  have hn := split_numerator (degreeMass J) (resistance J) (resistance_symm J)
  simp only [dl,dr,al,br,rr] at hn
  rw [clique_numerator,clique_numerator,cross_clique] at hn
  have hm : volume J=mass (p+1)+mass (b+1) := by
    unfold volume weightMass; rw [Fintype.sum_sum_type]
    simp only [dl,dr]
    exact congrArg₂ (·+·) (clique_mass p) (clique_mass b)
  rw [kemeny_eq_weighted_resistance]
  change weightedNumerator (degreeMass J) (resistance J) / volume J=_
  rw [hn,hm]
  simp [objective,resistanceNumerator]
  ring

private lemma attached_path_degree (q : ℕ) (i : Fin (q+1)) :
    degreeMass (comparatorPathNetwork q) i + Cut.cutDelta (0:Fin (q+1)) i+
      Cut.cutDelta (Fin.last q) i=2 := by
  classical
  let L : Finset (Fin (q+1)) := if 0 < i.val then {⟨i.val-1,by omega⟩} else ∅
  let U : Finset (Fin (q+1)) := if h : i.val < q then {⟨i.val+1,by omega⟩} else ∅
  have hn : (SimpleGraph.pathGraph (q+1)).neighborFinset i=L∪U := by
    ext j
    rw [SimpleGraph.mem_neighborFinset,SimpleGraph.pathGraph_adj]
    dsimp [L,U]; split_ifs <;> simp [Fin.ext_iff] <;> omega
  have hd : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro j hL hU
    dsimp [L] at hL; dsimp [U] at hU
    split_ifs at hL with h₁
    · split_ifs at hU with h₂
      · have h₃ := congrArg Fin.val (Finset.mem_singleton.mp hL)
        have h₄ := congrArg Fin.val (Finset.mem_singleton.mp hU)
        dsimp only at h₃ h₄
        omega
      · exact Finset.notMem_empty _ hU
    · exact Finset.notMem_empty _ hL
  rw [ofGraph_degreeMass_nat,← SimpleGraph.card_neighborFinset_eq_degree,hn,Finset.card_union_of_disjoint hd]
  have e0 : (i=(0:Fin (q+1))) ↔ i.val=0 :=
    ⟨fun he ↦ he ▸ rfl,fun he ↦ Fin.ext he⟩
  have e1 : i=Fin.last q ↔ i.val=q :=
    ⟨fun he ↦ he ▸ rfl,fun he ↦ Fin.ext he⟩
  simp only [Cut.cutDelta,e0,e1,Nat.cast_add]
  have left : (L.card:ℝ)+(if i.val=0 then (1:ℝ) else 0)=1 := by
    by_cases hi : 0 < i.val
    · simp [L,hi,Nat.ne_of_gt hi]
    · have z : i.val=0 := by omega
      simp [L,z]
  have right : (U.card:ℝ)+(if i.val=q then (1:ℝ) else 0)=1 := by
    by_cases hi : i.val < q
    · simp [U,hi,Nat.ne_of_lt hi]
    · have z : i.val=q := by omega
      simp [U,z]
  linarith only [left,right]

/-- Both endpoint-to-corridor weight sums equal I(I+1), including I=1. -/
private lemma path_mixed_left (a I : ℕ) :
    mixed (cliqueDegree a) (fun _ : Fin I ↦ 2) (fun i j ↦ cliqueTerminalDist a i+(j.val:ℝ)+1) =
      2*I*fromTerminal (a+1) + mass (a+1)*I*(I+1) := by
  rw [mixed_separable,clique_mass,clique_terminal_sum]
  have h : (∑j:Fin I, (2:ℝ)*j.val)=2*((I:ℝ)*(I-1)/2) := by rw [← Finset.mul_sum,sum_fin_cast]
  rw [h]; simp [weightMass]; ring

private lemma path_mixed_right (b I : ℕ) :
    mixed (fun _ : Fin I ↦ 2) (cliqueDegree b)
      (fun i j ↦ ((I:ℝ)-i.val)+cliqueTerminalDist b j+0) =
      2*I*fromTerminal (b+1) + mass (b+1)*I*(I+1) := by
  rw [mixed_separable,clique_mass,clique_terminal_sum]
  have h : (∑ i:Fin I, (2:ℝ)*((I:ℝ)-i.val))=2*((I:ℝ)^2-(I:ℝ)*(I-1)/2) := by
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,sum_fin_cast]
    simp; ring
  rw [h]; simp [weightMass]; ring

private lemma mixed_left_sum {S T U : Type*} [Fintype S] [Fintype T] [Fintype U]
    (d : S⊕T→ℝ) (e : U→ℝ) (R : S⊕T→U→ℝ) :
    mixed d e R = mixed (fun i↦d (.inl i)) e (fun i j↦R (.inl i) j) +
      mixed (fun i↦d (.inr i)) e (fun i j↦R (.inr i) j) := by
  unfold mixed; rw [Fintype.sum_sum_type]

abbrev positiveBarbell (a b q : ℕ) :=
  insertMiddle (completeNetwork (Fin (a+1))) (completeNetwork (Fin (b+1)))
    (comparatorPathNetwork q) 0 0 0 (Fin.last q)

/-- The graph has two cliques of sizes a+1 and b+1 and q+1 genuine
interior path vertices; all six blocks refer to its actual resistance. -/
theorem positive_barbell_objective (a b q : ℕ)
    (s : (Fin (a+1) ⊕ Fin (q+1)) ⊕ Fin (b+1)) :
    randomTarget (positiveBarbell a b q) s=objective (a+1) (b+1) (q+1) := by
  let J := positiveBarbell a b q
  let : Nontrivial ((Fin (a+1)⊕Fin (q+1))⊕Fin (b+1)) := ⟨⟨.inl (.inl 0),.inr 0,by simp⟩⟩
  have da (i : Fin (a+1)) : degreeMass J (.inl (.inl i))=cliqueDegree a i := by
    simpa [J,positiveBarbell,insertMiddle,join_unit_degree_left,Cut.cutDelta]
      using joined_clique_degree a i
  have db (i : Fin (b+1)) : degreeMass J (.inr i)=cliqueDegree b i := by
    simp only [J,insertMiddle,join_unit_degree_right,joined_clique_degree]
  have dp (i : Fin (q+1)) : degreeMass J (.inl (.inr i))=2 := by
    simpa [J,positiveBarbell,insertMiddle,join_unit_degree_left,join_unit_degree_right,Cut.cutDelta]
      using attached_path_degree q i
  have aa (i j : Fin (a+1)) : resistance J (.inl (.inl i)) (.inl (.inl j))=cliqueResistance a i j := by
    simp only [J,insertMiddle,unitJoin,join_resistance_left,all_clique_res]
  have bb (i j : Fin (b+1)) : resistance J (.inr i) (.inr j)=cliqueResistance b i j := by
    simp only [J,insertMiddle,unitJoin,join_resistance_right,all_clique_res]
  have pp (i j : Fin (q+1)) : resistance J (.inl (.inr i)) (.inl (.inr j))=|(i.val:ℝ)-j.val| := by
    simp only [J,insertMiddle,unitJoin,join_resistance_left,join_resistance_right,
      comparatorPathNetwork,path_resistance]
  have er (j : Fin (b+1)) : resistance (completeNetwork (Fin (b+1))) 0 j=cliqueTerminalDist b j := by
    rw [resistance_symm,endpoint_res]
  have ap (i : Fin (a+1)) (j : Fin (q+1)) :
      resistance J (.inl (.inl i)) (.inl (.inr j))=cliqueTerminalDist a i+(j.val:ℝ)+1 := by
    simp [J,insertMiddle,unitJoin,join_resistance_left,join_resistance_cross,
      endpoint_res,comparatorPathNetwork,path_resistance,abs_of_nonneg (show (0:ℝ)≤j.val from Nat.cast_nonneg _)]
    ring
  have pb (i : Fin (q+1)) (j : Fin (b+1)) :
      resistance J (.inl (.inr i)) (.inr j)=(((q+1:ℕ):ℝ)-i.val)+cliqueTerminalDist b j+0 := by
    have hi : (i.val:ℝ)≤q := by exact_mod_cast (show i.val≤q by omega)
    simp [J,insertMiddle,unitJoin,join_resistance_right,join_resistance_cross,
      er,comparatorPathNetwork,path_resistance,abs_of_nonpos (sub_nonpos.mpr hi)]
    ring
  have ab (i : Fin (a+1)) (j : Fin (b+1)) :
      resistance J (.inl (.inl i)) (.inr j)=cliqueTerminalDist a i+cliqueTerminalDist b j+(((q+1:ℕ):ℝ)+1) := by
    simp [J,insertMiddle,unitJoin,join_resistance_cross,endpoint_res,er,
      comparatorPathNetwork,path_resistance,abs_of_nonneg (show (0:ℝ)≤q from Nat.cast_nonneg _)]
    ring
  have hn := split_numerator (degreeMass J) (resistance J) (resistance_symm J)
  have hl := split_numerator (fun z ↦ degreeMass J (.inl z)) (fun z w ↦ resistance J (.inl z) (.inl w))
    (fun z w ↦ resistance_symm J (.inl z) (.inl w))
  rw [hl,mixed_left_sum] at hn
  simp_rw [da,db,dp,aa,bb,pp,ap,pb,ab] at hn
  rw [clique_numerator,clique_numerator,path_numerator,path_mixed_left,path_mixed_right,cross_clique] at hn
  have hm : volume J = mass (a+1)+mass (b+1)+2*((q+1:ℕ):ℝ) := by
    unfold volume weightMass
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp_rw [da,dp,db]
    change weightMass (cliqueDegree a)+(∑_ : Fin (q+1),(2:ℝ))+weightMass (cliqueDegree b)=_
    rw [clique_mass,clique_mass]
    simp
    ring
  rw [kemeny_eq_weighted_resistance]
  change weightedNumerator (degreeMass J) (resistance J) / volume J=_
  rw [hn,hm]
  unfold objective resistanceNumerator
  push_cast
  ring

private lemma realizes_on_card {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (J : Network X) (hJ : SimpleUnit J) (n : ℕ) (hn : Fintype.card X=n) (K : ℝ)
    (hK : ∀ s, randomTarget J s=K) :
    ∃ (G : SimpleGraph (Fin n)) (dG : DecidableRel G.Adj) (hG : G.Connected),
      ∀ s, randomTarget (@ofGraph _ _ _ G dG hG) s=K := by
  classical
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp
    (by simpa [←hn] using (Fintype.one_lt_card : 1<Fintype.card X))
  let e : X ≃ Fin n := (Fintype.equivFin X).trans (finCongr hn)
  obtain ⟨H,dH,hH,eH⟩ := simpleUnit_realization J hJ
  let : DecidableRel H.Adj := dH
  let G := H.comap e.symm
  let f : G ≃g H := SimpleGraph.Iso.comap e.symm H
  let dG : DecidableRel G.Adj := Classical.decRel _
  let : DecidableRel G.Adj := dG
  have hg := f.connected_iff.mpr hH
  refine ⟨G,dG,hg,fun s ↦ ?_⟩
  rw [randomTarget_graphIso G H hg hH f s (e.symm s),eH,hK]

/-- Every admissible parameter triple is the actual Kemeny value of a
connected graph on its own fixed Fin n. This includes I=0 and I=1. -/
theorem barbell_parameter_realization (a b I : ℕ) :
    ∃ (G : SimpleGraph (Fin ((a+1)+(b+1)+I))) (dG : DecidableRel G.Adj) (hG : G.Connected),
      ∀ s, randomTarget (@ofGraph _ _ _ G dG hG) s=objective (a+1) (b+1) I := by
  cases I with
  | zero =>
    let : Nontrivial (Fin (a+1)⊕Fin (b+1)) := ⟨⟨.inl 0,.inr 0,by simp⟩⟩
    exact realizes_on_card (directBarbell a b)
      (simpleUnit_join _ _ _ _ (simpleUnit_ofGraph _ _) (simpleUnit_ofGraph _ _)) _ (by simp) _
      (by simpa only [Nat.cast_zero] using direct_barbell_objective a b)
  | succ q =>
    let : Nontrivial ((Fin (a+1)⊕Fin (q+1))⊕Fin (b+1)) := ⟨⟨.inl (.inl 0),.inr 0,by simp⟩⟩
    refine realizes_on_card (positiveBarbell a b q) ?_ _ (by simp; omega) _ ?_
    · change SimpleUnit (unitJoin (unitJoin _ _ _ _) _ _ _)
      exact simpleUnit_join _ _ _ _ (simpleUnit_join _ _ _ _ (simpleUnit_ofGraph _ _)
        (simpleUnit_ofGraph _ _)) (simpleUnit_ofGraph _ _)
    · simpa only [Nat.cast_succ] using positive_barbell_objective a b q

/-- Once an actual global maximizer has been recognized as one of the
above graphs, no further robustness or near-balance assumption is needed:
every parameter competitor is an actual graph on exactly the same Fin n. -/
theorem recognized_maximizer_parameters (a b I : ℕ) (ha : 0<a) (hb : 0<b)
    (hn : 1000000≤a+b+I) (G : SimpleGraph (Fin (a+b+I))) [DecidableRel G.Adj]
    (hG : G.Connected) (x : Fin (a+b+I))
    (hval : randomTarget (ofGraph G hG) x=objective a b I)
    (hmax : ∀ (T : SimpleGraph (Fin (a+b+I))) (dT : DecidableRel T.Adj)
        (hT : T.Connected), randomTarget (@ofGraph _ _ _ T dT hT) x ≤ randomTarget (ofGraph G hG) x) :
    a=b ∧ a=(a+b+I+1)/3 := by
  apply maximizing_parameters_eventual a b I ha hb hn
  intro u v J hu hv hsize
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  have existsT := barbell_parameter_realization u v J
  change (u+1)+(v+1)+J=a+b+I at hsize
  rw [hsize] at existsT
  obtain ⟨T,dT,hT,hK⟩ := existsT
  calc _ = randomTarget (@ofGraph _ _ _ T dT hT) x := by simpa only [Nat.cast_succ] using (hK x).symm
       _ ≤ randomTarget (ofGraph G hG) x := hmax T dT hT
       _ = _ := hval

#print axioms direct_barbell_objective
#print axioms positive_barbell_objective
#print axioms recognized_maximizer_parameters
#print axioms barbell_parameter_realization
end
end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/BestCutCells.lean
SHA-256 3850dccadd8e38965636915e45a87894a3adbeedea99c543264262672f4a5be7

````lean
import KiwiLean.S0007.ExplicitCutStability

/-! Stability at the actual winning edge, with the two vertex-fiber labels
rather than merely scalar side totals. Every bound uses the same cut. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The active size outside the two chosen labels. -/
def cellRemainder (a : Q → ℝ) (α β : Q) : ℝ := (∑ i,a i)-a α-a β

/-- Named bounds for the same two opposite clusters of a cut. -/
structure DenseCutPair (q n : ℝ) (a W : Q → ℝ) (M : ℝ) (L : Finset Q) (α β : Q) : Prop where
  left_mem : α∈L
  right_mem : β∈Lᶜ
  distinct : α≠β
  left_side_lower : 333*n/1000≤∑ i∈L,a i
  right_side_lower : 333*n/1000≤∑ i∈Lᶜ,a i
  left_side_upper : (∑ i∈L,a i)≤334*n/1000
  right_side_upper : (∑ i∈Lᶜ,a i)≤334*n/1000
  left_size_lower : 3329*n/10000≤a α
  right_size_lower : 3329*n/10000≤a β
  left_missing : (a α)^2-W α≤90*q^6
  right_missing : (a β)^2-W β≤90*q^6
  remaining_nonneg : 0≤cellRemainder a α β
  remaining_le : cellRemainder a α β≤530*q^2
  remaining_mass : weightMass W-W α-W β≤(cellRemainder a α β)^2
  cross_le : W α*W β/M≤(∑ i,a i)^2/8
  budget_lower : n^2/20≤(∑ i,a i)^2/8

private lemma side_defects {q n a b x A : ℝ} (hn : n=q^4) (hap : 0<a) (hbp : 0<b)
    (ha : a≤334*n/1000) (hb : 333*n/1000≤b) (hgap : b*(a^2-x)≤88*a*q^6)
    (hdom : a*(a-A)≤a^2-x) : a^2-x≤90*q^6 ∧ a-A≤265*q^2 := by
  have hratio : 88*a≤90*b := by linarith only [ha,hb,hbp]
  have cap := mul_le_mul_of_nonneg_right hratio (show 0≤q^6 by positivity)
  have hmult := mul_le_mul_of_nonneg_left hdom hbp.le
  have loss : b*(a-A)≤88*q^6 := by
    apply (mul_le_mul_iff_right₀ hap).mp
    nlinarith only [hmult,hgap]
  constructor
  · apply (mul_le_mul_iff_right₀ hbp).mp
    nlinarith only [hgap,cap]
  · apply (mul_le_mul_iff_right₀ hbp).mp
    have hb' := mul_le_mul_of_nonneg_right hb (show 0≤265*q^2 by positivity)
    rw [hn] at hb'; nlinarith only [loss,hb',show 0≤q^6 by positivity]

/-- The near-saturation and the known total active size already force two
large opposite labels, each missing at most `90*q^6` square mass. -/
theorem dense_cells_of_cut_gap (a W : Q → ℝ) {q n M : ℝ} (L : Finset Q)
    (hq : 10^10≤q) (hn : n=q^4) (ha : ∀ i,0≤a i) (hw : ∀ i,0≤W i)
    (hsq : ∀ i,W i≤(a i)^2) (hM : 0<M) (htot : weightMass W≤M)
    (hs : |(∑ i,a i)-2*n/3|≤13*q^3)
    (hgap : (∑ i,a i)^2/8-massOn W L*massOn W Lᶜ/M≤22*q^6) :
    ∃ α β,DenseCutPair q n a W M L α β := by
  classical
  let A := ∑ i∈L,a i
  let B := ∑ i∈Lᶜ,a i
  let x := ∑ i∈L,W i
  let y := ∑ i∈Lᶜ,W i
  let g := (A+B)^2/8-x*y/M
  have ab : A+B=∑ i,a i := Finset.sum_add_sum_compl L a
  have xy : x+y=weightMass W := Finset.sum_add_sum_compl L W
  have sqmass (S : Finset Q) : (∑ i∈S,W i)≤(∑ i∈S,a i)^2 :=
    (Finset.sum_le_sum fun i _ ↦ hsq i).trans (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ ha i)
  have Ap : 0≤A := sum_nonneg fun i _ ↦ ha i
  have Bp : 0≤B := sum_nonneg fun i _ ↦ ha i
  have xp : 0≤x := sum_nonneg fun i _ ↦ hw i
  have yp : 0≤y := sum_nonneg fun i _ ↦ hw i
  have ine := inverse_cut_budget Ap Bp xp yp (sqmass L) (sqmass Lᶜ) hM (xy.le.trans htot)
  change (A-B)^2≤8*g ∧ B*(A^2-x)≤4*A*g ∧ A*(B^2-y)≤4*B*g at ine
  have gap : g≤22*q^6 := by
    dsimp only [g]; rw [ab]; simpa only [massOn_sum] using hgap
  have qp : 0<q := by linarith only [hq]
  have np : 0<n := by rw [hn]; positivity
  have sep : |A-B|≤14*q^3 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]; nlinarith only [ine.1,gap,show 0≤q^6 by positivity]
  have small : 14*q^3≤n/3000 := by
    have hh := mul_le_mul_of_nonneg_right (show 42000≤q by linarith only [hq]) (show 0≤q^3 by positivity)
    rw [hn];nlinarith only [hh]
  rw [←ab] at hs
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  obtain ⟨zl,zu⟩ := abs_le.mp sep
  have q3p : 0≤q^3 := by positivity
  have al : 333*n/1000≤A := by linarith only [hl,zl,small,q3p]
  have bl : 333*n/1000≤B := by linarith only [hl,zu,small,q3p]
  have au : A≤334*n/1000 := by linarith only [hu,zu,small,q3p,np]
  have bu : B≤334*n/1000 := by linarith only [hu,zl,small,q3p,np]
  have aP : 0<A := by linarith only [al,np]
  have bP : 0<B := by linarith only [bl,np]
  have nonempty (S : Finset Q) (h : 0<∑ i∈S,a i) : S.Nonempty := by
    by_contra! h'; rw [h'] at h; simp at h
  obtain ⟨α,hα,hα₁,hα₂,hα₃⟩ := dominant_cut_cluster a W ha hsq L (nonempty _ aP)
  obtain ⟨β,hβ,hβ₁,hβ₂,hβ₃⟩ := dominant_cut_cluster a W ha hsq Lᶜ (nonempty _ bP)
  have di : α≠β := fun he ↦ (Finset.mem_compl.mp hβ) (he ▸ hα)
  have cA := mul_le_mul_of_nonneg_left gap (show 0≤4*A by positivity)
  have cB := mul_le_mul_of_nonneg_left gap (show 0≤4*B by positivity)
  obtain ⟨ax,remA⟩ := side_defects hn aP bP au bl
    (show B*(A^2-x)≤88*A*q^6 by nlinarith only [ine.2.1,cA]) hα₁
  obtain ⟨byy,remB⟩ := side_defects hn bP aP bu al
    (show A*(B^2-y)≤88*B*q^6 by nlinarith only [ine.2.2,cB]) hβ₁
  have aα : a α≤A := single_le_sum (fun i _ ↦ ha i) hα
  have aβ : a β≤B := single_le_sum (fun i _ ↦ ha i) hβ
  have X : cellRemainder a α β=(A-a α)+(B-a β) := by
    unfold cellRemainder; rw [←ab]; ring
  have small₂ : 265*q^2≤n/10000 := by
    have big : 2650000≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
    have hh := mul_le_mul_of_nonneg_right big (sq_nonneg q)
    rw [hn];nlinarith only [hh]
  have left_rem : (∑ i∈L.erase α,W i)=x-W α := by
    have z := Finset.add_sum_erase L W hα; change W α+_=x at z; linarith only [z]
  have right_rem : (∑ i∈Lᶜ.erase β,W i)=y-W β := by
    have z := Finset.add_sum_erase Lᶜ W hβ; change W β+_=y at z; linarith only [z]
  rw [left_rem] at hα₃; rw [right_rem] at hβ₃
  change x-W α≤(A-a α)^2 at hα₃
  change y-W β≤(B-a β)^2 at hβ₃
  have crossprod := mul_le_mul (show W α≤x from single_le_sum (fun i _ ↦ hw i) hα)
    (show W β≤y from single_le_sum (fun i _ ↦ hw i) hβ) (hw β) xp
  have cross : x*y/M≤(∑ i,a i)^2/8 := by
    apply (div_le_iff₀ hM).mpr
    have hh := cut_budget_of_clusters a W ha hw hsq htot L
    rw [massOn_sum,massOn_sum] at hh
    calc _ ≤ _ := hh
         _ = _ := by ring
  have budget : n^2/20≤(∑ i,a i)^2/8 := by
    have hsum : (2*n/3 - n/1000)≤A+B := by linarith only [al,bl,np]
    have z := pow_le_pow_left₀ (by linarith only [np] : 0≤2*n/3-n/1000) hsum 2
    rw [←ab]; nlinarith only [z,sq_nonneg n]
  exact ⟨α,β,{
    left_mem := hα
    right_mem := hβ
    distinct := di
    left_side_lower := al
    right_side_lower := bl
    left_side_upper := au
    right_side_upper := bu
    left_size_lower := by linarith only [al,remA,small₂]
    right_size_lower := by linarith only [bl,remB,small₂]
    left_missing := hα₂.trans ax
    right_missing := hβ₂.trans byy
    remaining_nonneg := by rw [X]; exact add_nonneg (sub_nonneg.mpr aα) (sub_nonneg.mpr aβ)
    remaining_le := by rw [X];linarith only [remA,remB]
    remaining_mass := by rw [X,←xy]; nlinarith only [hα₃,hβ₃,mul_nonneg (sub_nonneg.mpr aα) (sub_nonneg.mpr aβ)]
    cross_le := (div_le_div_of_nonneg_right crossprod hM.le).trans cross
    budget_lower := budget }⟩

#print axioms dense_cells_of_cut_gap
end
end KiwiLean.S0007

````

## KiwiLean/S0007/BridgeInsertion.lean
SHA-256 2a0749ff4d5ddd631464071f8135dee605c2683a1652ac8b85867504969448b0

````lean
import KiwiLean.S0007.SpanningSwitch
import KiwiLean.S0007.ComponentResistances

/-! A graph-level version of the corridor-subdivision argument in S0007 §3:
inserting a middle network between the two old sides preserves within-side
effective resistances, increases every old cross resistance by 1+R_middle,
and changes the degree volume by precisely vol_middle+2. -/
open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical
variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U]

lemma join_unit_degree_left (A : Network V) (B : Network W) (p : V) (q : W) (i : V) :
    degreeMass (unitJoin A B p q) (.inl i) = degreeMass A i+Cut.cutDelta p i := by
  unfold degreeMass
  rw [Fintype.sum_sum_type]
  change (∑ j, A.c i j)+(∑ j : W, if i=p ∧ j=q then (1:ℝ) else 0)=_
  by_cases h : i=p <;> simp [Cut.cutDelta,h]

lemma join_unit_degree_right (A : Network V) (B : Network W) (p : V) (q : W) (j : W) :
    degreeMass (unitJoin A B p q) (.inr j) = degreeMass B j+Cut.cutDelta q j := by
  unfold degreeMass
  rw [Fintype.sum_sum_type]
  change (∑ i : V, if j=q ∧ i=p then (1:ℝ) else 0)+(∑ i, B.c j i)=_
  by_cases h : j=q <;> simp [Cut.cutDelta,h,add_comm]

lemma join_unit_volume (A : Network V) (B : Network W) (p : V) (q : W) :
    volume (unitJoin A B p q) = volume A+volume B+2 := by
  unfold volume weightMass
  rw [Fintype.sum_sum_type]
  simp only [join_unit_degree_left,join_unit_degree_right,Finset.sum_add_distrib]
  simp [Cut.cutDelta]
  ring

def oldEmbed (U : Type*) : (V⊕W) ↪ ((V⊕U)⊕W) :=
  (Function.Embedding.inl : V ↪ V⊕U).sumMap (Function.Embedding.refl W)

def insertMiddle (A : Network V) (B : Network W) (P : Network U) (p : V) (q : W)
    (u v : U) : Network ((V⊕U)⊕W) :=
  unitJoin (unitJoin A P p u) B (.inr v) q

lemma inserted_cross (A : Network V) (B : Network W) (P : Network U) (p : V) (q : W)
    (u v : U) (i : V) (j : W) :
    resistance (insertMiddle A B P p q u v) (.inl (.inl i)) (.inr j) =
       resistance (unitJoin A B p q) (.inl i) (.inr j) + (1+resistance P u v) := by
  unfold insertMiddle unitJoin
  rw [join_resistance_cross,join_resistance_cross,join_resistance_cross]
  ring

lemma inserted_degree_old (A : Network V) (B : Network W) (P : Network U) (p : V) (q : W)
    (u v : U) (i : V⊕W) :
    degreeMass (insertMiddle A B P p q u v) (oldEmbed U i) =
    degreeMass (unitJoin A B p q) i := by
  rcases i with i|j
  · change degreeMass (unitJoin (unitJoin A P p u) B (Sum.inr v) q) (.inl (.inl i))=_
    rw [join_unit_degree_left,join_unit_degree_left,join_unit_degree_left]
    simp [Cut.cutDelta]
  · change degreeMass (unitJoin (unitJoin A P p u) B (Sum.inr v) q) (.inr j)=_
    rw [join_unit_degree_right,join_unit_degree_right]

lemma weightSum_embeds {X Y : Type*} [Fintype X] [Fintype Y] (e : X ↪ Y)
    (d : X → ℝ) (D : Y → ℝ) (R : Y → Y → ℝ) (hD : ∀ i, 0 ≤ D i)
    (hR : ∀ i j, 0 ≤ R i j) (he : ∀ i, D (e i)=d i) :
    weightedNumerator d (fun i j ↦ R (e i) (e j)) ≤ weightedNumerator D R := by
  classical
  have monotoneSum (f : Y → ℝ) (hf : ∀ j, 0 ≤ f j) :
      ∑ i, f (e i) ≤ ∑ j, f j := by
    calc
      _ = ∑ j ∈ univ.map e, f j := by rw [Finset.sum_map]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ ↦ hf j)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold weightSum
  simp_rw [← he]
  exact (Finset.sum_le_sum fun i _ ↦ monotoneSum (fun j ↦ D (e i)*D j*R (e i) j)
    (fun j ↦ mul_nonneg (mul_nonneg (hD _) (hD _)) (hR _ _))).trans
      (monotoneSum (fun i ↦ ∑ j, D i*D j*R i j) (fun i ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (hD _) (hD _)) (hR _ _)))

/-- The normalized cost comparison with no free resistance hypotheses.
For a path on r vertices the added volume is 2r and old cross-pair gain r. -/
theorem insert_middle_lower (A : Network V) (B : Network W) (P : Network U)
    (p : V) (q : W) (u v : U) (s : V⊕W) (t : (V⊕U)⊕W) :
    let J := unitJoin A B p q
    let C := insertMiddle A B P p q u v
    let L := leftVertices V W
    let κ := 1+resistance P u v
    (volume J*randomTarget J s + κ*massOn (degreeMass J) L*massOn (degreeMass J) Lᶜ) /
      (volume J+volume P+2) ≤ randomTarget C t := by
  let : Nontrivial (V⊕W) := ⟨⟨.inl p,.inr q,by simp⟩⟩
  let : Nontrivial ((V⊕U)⊕W) := ⟨⟨.inl (.inl p),.inr q,by simp⟩⟩
  let J := unitJoin A B p q
  let C := insertMiddle A B P p q u v
  let L := leftVertices V W
  let κ := 1+resistance P u v
  let e := (oldEmbed U : (V⊕W) ↪ ((V⊕U)⊕W))
  let R := fun i j ↦ resistance C (e i) (e j)
  have hκ : 0 ≤ κ := by dsimp [κ]; linarith [resistance_nonneg P u v]
  have hcross (i : V) (j : W) : R (.inl i) (.inr j) = resistance J (.inl i) (.inr j)+κ :=
    inserted_cross A B P p q u v i j
  have hrev (i j : V⊕W) : R i j = R j i := resistance_symm C _ _
  have hmono (i j : V⊕W) : resistance J i j ≤ R i j := by
    rcases i with i|i <;> rcases j with j|j
    · change _ ≤ resistance (unitJoin (unitJoin A P p u) B (Sum.inr v) q) (.inl (.inl i)) (.inl (.inl j))
      simp only [unitJoin,J,join_resistance_left]; rfl
    · rw [hcross]; linarith only [hκ]
    · rw [hrev,resistance_symm J,hcross]; linarith only [hκ]
    · change _ ≤ resistance (unitJoin (unitJoin A P p u) B (Sum.inr v) q) (.inr i) (.inr j)
      simp only [unitJoin,J,join_resistance_right]; rfl
  have c1 : ∀ i∈L, ∀ j∈Lᶜ, resistance J i j+κ ≤ R i j := by
    rintro (i|i) hi (j|j) hj
    · simp [L,leftVertices] at hj
    · exact (hcross i j).ge
    · simp [L,leftVertices] at hi
    · simp [L,leftVertices] at hi
  have c2 : ∀ j∈Lᶜ, ∀ i∈L, resistance J j i+κ ≤ R j i := by
    intro j hj i hi
    rw [hrev,resistance_symm J]
    exact c1 i hi j hj
  have localBound := cross_loss L Lᶜ κ disjoint_compl_right (degreeMass_nonneg J)
    (fun i j ↦ mul_le_mul_of_nonneg_left (hmono i j)
      (mul_nonneg (degreeMass_nonneg J i) (degreeMass_nonneg J j))) c1 c2
  have hlarge := weightSum_embeds e (degreeMass J) (degreeMass C) (resistance C)
    (degreeMass_nonneg C) (resistance_nonneg C) (inserted_degree_old A B P p q u v)
  change weightedNumerator (degreeMass J) R ≤ _ at hlarge
  have hvol : volume C=volume J+volume P+2 := by
    simp [C,J,insertMiddle,join_unit_volume]; ring
  have hbase : volume J*randomTarget J s=weightedNumerator (degreeMass J) (resistance J) := by
    rw [kemeny_eq_weighted_resistance,weightedK]
    change volume J * (_ / volume J)=_
    field_simp [(volume_pos J).ne']
  change (volume J*randomTarget J s+κ*massOn (degreeMass J) L*massOn (degreeMass J) Lᶜ) /
    (volume J+volume P+2) ≤ randomTarget C t
  rw [← hvol,hbase,kemeny_eq_weighted_resistance,weightedK]
  exact div_le_div_of_nonneg_right (by linarith only [localBound,hlarge]) (volume_pos C).le

#print axioms insert_middle_lower
end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/BridgeResistance.lean
SHA-256 78ca7e5000f6dfa2ab3f7f9e14d45b661a8d592c8bd806c358dd75be38776df0

````lean
import KiwiLean.S0007.KemenyWalk

/-! Any collection of different edges each separating the terminals gives
a corresponding lower bound on effective resistance. This is the electrical
implication behind (2) of the shape manuscript, stated with ordinary graph
edge deletion and reachability rather than an assumed flow bound. -/
open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)

private lemma flux_single_cross (s t a b : V) (A : Finset V) (hs : s ∈ A)
    (ht : t ∉ A) (ha : a ∈ A) (hb : b ∉ A) (hab : G.Adj a b)
    (honly : ∀ i ∈ A, ∀ j ∉ A, G.Adj i j → i=a ∧ j=b) :
    voltage (ofGraph G hG) s t a-voltage (ofGraph G hG) s t b = 1 := by
  let N := ofGraph G hG
  let v := voltage N s t
  let f := fun i j ↦ N.c i j*(v i-v j)
  have flux := Cut.symm_flux_identity N.c v A N.symm
  change (∑ i ∈ A, Cut.fullL N.c v i) = ∑ i ∈ A, ∑ j ∈ Aᶜ, f i j at flux
  have source : (∑ i ∈ A, Cut.fullL N.c v i) = 1 := by
    simp [v, voltage_laplacian, Cut.cutDelta, Finset.sum_sub_distrib, hs, ht]
  have hzero (i j : V) (hi : i ∈ A) (hj : j ∈ Aᶜ) (h : ¬(i=a ∧ j=b)) : f i j = 0 := by
    have hn : ¬G.Adj i j := fun had ↦ h (honly i hi j (Finset.mem_compl.mp hj) had)
    simp [f,N, ofGraph,hn]
  have lone : (∑ i ∈ A, ∑ j ∈ Aᶜ, f i j) = f a b := by
    rw [Finset.sum_eq_single a]
    · apply Finset.sum_eq_single b
      · intro j hj hjb; exact hzero a j ha hj (by simp [hjb])
      · intro h; exact (h (Finset.mem_compl.mpr hb)).elim
    · intro i hi hia
      exact Finset.sum_eq_zero fun j hj ↦ hzero i j hi hj (by simp [hia])
    · intro h; exact (h ha).elim
  rw [source,lone] at flux
  simpa [f,N,ofGraph,hab,v] using flux.symm

/-- Deleting a separating edge forces a unit voltage drop across it in
one of its two orientations. -/
theorem deleted_bridge_drop (s t a b : V)
    (hd : ¬ (G.deleteEdges {s(a,b)}).Reachable s t) :
    G.Adj a b ∧ |voltage (ofGraph G hG) s t a-voltage (ofGraph G hG) s t b|=1 := by
  classical
  let H := G.deleteEdges {s(a,b)}
  let A := univ.filter (H.Reachable s)
  have memA (i : V) : i ∈ A ↔ H.Reachable s i := by simp [A]
  have hs : s ∈ A := (memA s).2 SimpleGraph.Reachable.rfl
  have ht : t ∉ A := fun h ↦ hd ((memA t).1 h)
  have hn : A ≠ univ := fun h ↦ ht (h ▸ mem_univ t)
  obtain ⟨i,hi,j,hj,hpos⟩ := (ofGraph G hG).connected A ⟨s,hs⟩ hn
  have hadj : G.Adj i j := by
    by_contra h
    simp [ofGraph,h] at hpos
  have cross (u : V) (hu : u ∈ A) (w : V) (hw : w ∉ A) (huv : G.Adj u w) :
      s(u,w) = s(a,b) := by
    by_contra h
    have ha : H.Adj u w := SimpleGraph.deleteEdges_adj.mpr ⟨huv,by simpa using h⟩
    exact hw ((memA w).2 (((memA u).1 hu).trans ha.reachable))
  have hone (u : V) (hu : u ∈ A) (w : V) (hw : w ∉ A) (huv : G.Adj u w) :
      u=i ∧ w=j := by
    have he := Sym2.eq_iff.mp ((cross u hu w hw huv).trans (cross i hi j hj hadj).symm)
    rcases he with he | ⟨huj,_⟩
    · exact he
    · exact (hj (huj ▸ hu)).elim
  have he := flux_single_cross G hG s t i j A hs ht hi hj hadj hone
  rcases Sym2.eq_iff.mp (cross i hi j hj hadj) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨hadj,by rw [he]; norm_num⟩
  · refine ⟨hadj.symm, ?_⟩
    rw [abs_sub_comm,he]
    norm_num

/-- Any finite family of distinct *unordered* edges individually separating
two vertices contributes a unit of resistance per edge. -/
theorem separated_by_many_edges {I : Type*} [Fintype I] (s t : V)
    (a b : I → V) (hn : Function.Injective (fun k ↦ s(a k, b k)))
    (hsep : ∀ k, ¬ (G.deleteEdges {s(a k,b k)}).Reachable s t) :
    (Fintype.card I : ℝ) ≤ resistance (ofGraph G hG) s t := by
  classical
  let N := ofGraph G hG
  let v := voltage N s t
  let F := fun i j ↦ if v i > v j then N.c i j*(v i-v j)^2 else 0
  have hF (i j : V) : 0 ≤ F i j := by
    dsimp only [F]; split <;> first | exact mul_nonneg (N.nonneg _ _) (sq_nonneg _) | rfl
  have sumF : (∑ i, ∑ j, F i j) = resistance N s t := by
    have split (i j : V) : N.c i j*(v i-v j)^2 = F i j+F j i := by
      change _ = (if _ then _ else _) + (if _ then _ else _)
      rcases lt_trichotomy (v i) (v j) with h|h|h
      · simp [h, not_lt.mpr h.le, N.symm j i, sub_sq_comm (v j)]
      · simp [h]
      · simp [h, not_lt.mpr h.le]
    have h := (Cut.fullL_energy N.c N.symm v)
    have hV := voltage_pair N v s t
    change (∑ i, v i * Cut.fullL N.c v i) = resistance N s t - voltage N s t t at hV
    rw [voltage_ground,sub_zero] at hV
    simp_rw [split,Finset.sum_add_distrib] at h
    have hc : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := Finset.sum_comm
    linarith
  let p := fun k ↦ if v (a k) > v (b k) then (a k,b k) else (b k,a k)
  have ep (k : I) : s((p k).1, (p k).2) = s(a k,b k) := by
    dsimp only [p]; split <;> simp [Sym2.eq_swap]
  let e : I ↪ V × V := ⟨p,fun k l h ↦ hn ((ep k).symm.trans
    ((congrArg (fun q : V×V ↦ s(q.1,q.2)) h).trans (ep l)))⟩
  have val (k : I) : F (e k).1 (e k).2 = 1 := by
    obtain ⟨hadj,hv⟩ := deleted_bridge_drop G hG s t (a k) (b k) (hsep k)
    change |v (a k)-v (b k)| = 1 at hv
    by_cases h : v (a k) > v (b k)
    · rw [abs_of_pos (sub_pos.mpr h)] at hv
      change F (p k).1 (p k).2 = _
      simp [p,h,F,hv,N,ofGraph,hadj]
    · have h' : v (a k) < v (b k) := by
        rcases lt_or_eq_of_le (le_of_not_gt h) with hh|hh
        · exact hh
        · rw [hh,sub_self,abs_zero] at hv; norm_num at hv
      rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h')] at hv
      change F (p k).1 (p k).2 = _
      simp [p,h,h',F,hv,N,ofGraph,hadj.symm]
  calc
    (Fintype.card I : ℝ) = ∑ k : I, F (e k).1 (e k).2 := by simp [val]
    _ = ∑ q ∈ univ.map e, F q.1 q.2 := by rw [Finset.sum_map]
    _ ≤ ∑ q : V×V, F q.1 q.2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun q _ _ ↦ hF q.1 q.2)
    _ = ∑ i, ∑ j, F i j := Fintype.sum_prod_type _
    _ = _ := sumF

#print axioms separated_by_many_edges
end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/BridgeSeries.lean
SHA-256 1e0431a453f491b159ecc4eb4b8015985e315ab27e410c102b9d30afb55088e9

````lean
import KiwiLean.S0007.ElectricalNetwork

/-! Exact series law for two arbitrary connected networks joined by one
bridge of any positive conductance. This computes old-pair resistances
from the actual composite Laplacian: within one side they stay fixed;
across the bridge its reciprocal conductance is added. -/
open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private def joinC (A : Network V) (B : Network W) (p : V) (q : W) (k : ℝ) :
    V ⊕ W → V ⊕ W → ℝ
  | .inl i, .inl j => A.c i j
  | .inr i, .inr j => B.c i j
  | .inl i, .inr j => if i=p ∧ j=q then k else 0
  | .inr i, .inl j => if i=q ∧ j=p then k else 0

def bridgeJoin (A : Network V) (B : Network W) (p : V) (q : W) (k : ℝ) (hk : 0 < k) :
    Network (V ⊕ W) where
  c := joinC A B p q k
  nonneg := by
    rintro (i|i) (j|j)
    · exact A.nonneg _ _
    · change 0 ≤ (if _ then k else 0); split <;> first | exact hk.le | rfl
    · change 0 ≤ (if _ then k else 0); split <;> first | exact hk.le | rfl
    · exact B.nonneg _ _
  symm := by
    rintro (i|i) (j|j)
    · exact A.symm i j
    · simp [joinC,and_comm]
    · simp [joinC,and_comm]
    · exact B.symm i j
  connected := by
    apply Cut.pathIrreducible_cut
    let r := fun i j ↦ 0 < joinC A B p q k i j
    have left (i j : V) : Relation.ReflTransGen r (.inl i) (.inl j) :=
      Relation.ReflTransGen.lift Sum.inl (fun _ _ h ↦ h) i j
        (Cut.cutIrreducible_path A.c A.connected i j)
    have right (i j : W) : Relation.ReflTransGen r (.inr i) (.inr j) :=
      Relation.ReflTransGen.lift Sum.inr (fun _ _ h ↦ h) i j
        (Cut.cutIrreducible_path B.c B.connected i j)
    have cross : Relation.ReflTransGen r (.inl p) (.inr q) := .single (by simpa [r,joinC] using hk)
    have back : Relation.ReflTransGen r (.inr q) (.inl p) := .single (by simpa [r,joinC] using hk)
    rintro (i|i) (j|j)
    · exact left i j
    · exact ((left i p).trans cross).trans (right q j)
    · exact ((right i q).trans back).trans (left p j)
    · exact right i j

variable (A : Network V) (B : Network W) (p : V) (q : W) (k : ℝ) (hk : 0 < k)

lemma join_left_L (f : V ⊕ W → ℝ) (i : V) :
    Cut.fullL (bridgeJoin A B p q k hk).c f (.inl i) =
      Cut.fullL A.c (fun j ↦ f (.inl j)) i +
      Cut.cutDelta p i * (k*(f (.inl p)-f (.inr q))) := by
  unfold Cut.fullL
  rw [Fintype.sum_sum_type]
  congr 1
  by_cases hi : i=p
  · subst i; simp [bridgeJoin,joinC,Cut.cutDelta,ite_mul]
  · simp [bridgeJoin,joinC,Cut.cutDelta,hi]

lemma join_right_L (f : V ⊕ W → ℝ) (i : W) :
    Cut.fullL (bridgeJoin A B p q k hk).c f (.inr i) =
      Cut.fullL B.c (fun j ↦ f (.inr j)) i +
      Cut.cutDelta q i * (k*(f (.inr q)-f (.inl p))) := by
  unfold Cut.fullL
  rw [Fintype.sum_sum_type,add_comm]
  congr 1
  by_cases hi : i=q
  · subst i; simp [bridgeJoin,joinC,Cut.cutDelta,ite_mul]
  · simp [bridgeJoin,joinC,Cut.cutDelta,hi]

lemma resistance_of_unit_solution (N : Network V) (s t : V) (f : V → ℝ)
    (h : ∀ i, Cut.fullL N.c f i = Cut.cutDelta s i-Cut.cutDelta t i) :
    resistance N s t = f s-f t := by
  have he := voltage_pair N f s t
  simp_rw [h] at he
  rw [sum_injection, voltage_ground, sub_zero] at he
  exact he

private lemma laplacian_shift (N : Network V) (f : V → ℝ) (z : ℝ) (i : V) :
    Cut.fullL N.c (fun j ↦ f j+z) i = Cut.fullL N.c f i := by
  simp [Cut.fullL]

/-- Summing the left terminal resistance, bridge resistance, and right
terminal resistance is exact for every cross pair. -/
theorem join_resistance_cross (s : V) (t : W) :
    resistance (bridgeJoin A B p q k hk) (.inl s) (.inr t) =
       resistance A s p + 1/k + resistance B q t := by
  let L := voltage A s p
  let R := voltage B q t
  let C := 1/k + resistance B q t
  let f : V ⊕ W → ℝ := Sum.elim (fun i ↦ L i+C) R
  have hd : k*(f (.inl p)-f (.inr q)) = 1 := by
    change k*((voltage A s p p + (1/k+resistance B q t))-resistance B q t) = 1
    rw [voltage_ground]
    field_simp [hk.ne']
    ring
  have hd' : k*(f (.inr q)-f (.inl p)) = -1 := by linarith only [hd]
  have h := resistance_of_unit_solution (bridgeJoin A B p q k hk) (.inl s) (.inr t) f (by
    rintro (i|j)
    · rw [join_left_L,hd]
      change Cut.fullL A.c (fun i ↦ L i+C) i + _ = _
      rw [laplacian_shift]
      dsimp only [L]
      rw [voltage_laplacian]
      simp [Cut.cutDelta]
    · rw [join_right_L,hd']
      change Cut.fullL B.c (voltage B q t) j + _ = _
      rw [voltage_laplacian]
      simp [Cut.cutDelta]
      ring)
  change _ = (resistance A s p+C) - voltage B q t t at h
  rw [voltage_ground,sub_zero] at h
  rw [h]; dsimp only [C]; ring

/-- Attaching a connected network at a single bridge does not change any
resistance internal to the old component. -/
theorem join_resistance_left (s t : V) :
    resistance (bridgeJoin A B p q k hk) (.inl s) (.inl t) = resistance A s t := by
  let v := voltage A s t
  let f : V ⊕ W → ℝ := Sum.elim v (fun _ ↦ v p)
  have he : f (.inl p) = f (.inr q) := rfl
  have h := resistance_of_unit_solution (bridgeJoin A B p q k hk) (.inl s) (.inl t) f (by
    rintro (i|j)
    · rw [join_left_L,he,sub_self,mul_zero,mul_zero,add_zero]
      change Cut.fullL A.c (voltage A s t) i = _
      rw [voltage_laplacian]; simp [Cut.cutDelta]
    · rw [join_right_L,← he,sub_self,mul_zero,mul_zero,add_zero]
      change Cut.fullL B.c (fun _ ↦ v p) j = _
      simp [Cut.fullL,Cut.cutDelta])
  change _ = resistance A s t-voltage A s t t at h
  simpa only [voltage_ground,sub_zero] using h

theorem join_resistance_right (s t : W) :
    resistance (bridgeJoin A B p q k hk) (.inr s) (.inr t) = resistance B s t := by
  let v := voltage B s t
  let f : V ⊕ W → ℝ := Sum.elim (fun _ ↦ v q) v
  have he : f (.inl p) = f (.inr q) := rfl
  have h := resistance_of_unit_solution (bridgeJoin A B p q k hk) (.inr s) (.inr t) f (by
    rintro (i|j)
    · rw [join_left_L,he,sub_self,mul_zero,mul_zero,add_zero]
      change Cut.fullL A.c (fun _ ↦ v q) i = _
      simp [Cut.fullL,Cut.cutDelta]
    · rw [join_right_L,← he,sub_self,mul_zero,mul_zero,add_zero]
      change Cut.fullL B.c (voltage B s t) j = _
      rw [voltage_laplacian]; simp [Cut.cutDelta])
  change _ = resistance B s t-voltage B s t t at h
  simpa only [voltage_ground,sub_zero] using h

#print axioms join_resistance_cross
#print axioms join_resistance_left
#print axioms join_resistance_right
end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/CanonicalBarbell.lean
SHA-256 2ff230d91b2e4447dfc18d203c5c4b7e56796e3f4196e672249a3448ceb21467

````lean
import KiwiLean.S0007.ActualMaxParameters

/-! Concrete, single isomorphism representative at each sufficiently large
order. The graph on its fixed labels really has the conductances of the two
joined complete graphs and path. Finite attainment makes uniqueness nonvacuous. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical

/-- The actual ordered model with two (a+1)-cliques and m+1 internal vertices. -/
def balancedBareGraph (a m : ℕ) : SimpleGraph ((Fin (a+1)⊕Fin (m+1))⊕Fin (a+1)) where
  Adj i j := i≠j ∧ 0<(positiveBarbell a a m).c i j
  symm := ⟨fun i j h ↦ ⟨h.1.symm,(positiveBarbell a a m).symm i j ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Exact representative: two floor((n+1)/3)-cliques and the path of
n−2*floor((n+1)/3)+1 edges. Subtractions are saturated only at small n,
which is never in the exact extremal theorem. -/
abbrev canonicalKemenyGraph (n : ℕ) := balancedBareGraph ((n+1)/3-1) (n-2*((n+1)/3)-1)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Simultaneous fixed-vertex graph existence and attained maximum, with a
specified starting vertex. The connected candidate family is nonempty. -/
theorem exists_global_kemeny_maximizer (x : V) :
    ∃ (G : SimpleGraph V) (dG : DecidableRel G.Adj) (hG : G.Connected),
      @IsGlobalKemenyMaximizer V _ _ G dG hG x := by
  classical
  let C := (univ : Finset (SimpleGraph V)).filter (·.Connected)
  let val (G : SimpleGraph V) : ℝ := if h : G.Connected then randomTarget (ofGraph G h) x else 0
  have ne : C.Nonempty := ⟨⊤,mem_filter.mpr ⟨mem_univ _,SimpleGraph.connected_top⟩⟩
  obtain ⟨G,hG,hbest⟩ := Finset.exists_max_image C val ne
  have hc : G.Connected := (mem_filter.mp hG).2
  refine ⟨G,Classical.decRel _,hc,?_⟩
  intro H dH hH
  have hin : H∈C := mem_filter.mpr ⟨mem_univ _,hH⟩
  have win := hbest H hin
  simp only [val,dite_eq_left hH,dite_eq_left hc] at win
  have de : dH=Classical.decRel H.Adj := Subsingleton.elim _ _
  subst dH; exact win

/-- Given the literal spanning and bare-edge conclusions of the switches,
the original graph is isomorphic to the *same* graph for every maximizer
on this n. This gives uniqueness, not just numerical equality. -/
theorem bare_spanning_maximizer_iso_canonical (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (x : V) (hm : IsGlobalKemenyMaximizer G hG x)
    (hn : 1000000≤Fintype.card V) (A B : Finset V) {s t : V} (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (hU : (A∪corridorInterior p)∪B=univ) (hcov : G=corridorSupportGraph A B p) :
    Nonempty (canonicalKemenyGraph (Fintype.card V) ≃g G) := by
  classical
  obtain ⟨eqAB,hA,hsize,_⟩ := bare_spanning_maximizer_parameters G hG x hm hn A B p hs ht
    hsC htC hmin m hD hU hcov
  let n := Fintype.card V
  let a := (n+1)/3-1
  have pA : 0<A.card := Finset.card_pos.mpr ⟨s,hs⟩
  have ha : A.card=a+1 := by dsimp [a,n]; omega
  have hb : B.card=a+1 := eqAB.symm.trans ha
  have hi : n-2*((n+1)/3)-1=m := by dsimp [n]; omega
  obtain ⟨iso,_,_⟩ := actual_spanning_barbell_isomorphism hG A B p hs ht hsC htC hmin m hD hU hcov
  let s' : A := ⟨s,hs⟩
  let t' : B := ⟨t,ht⟩
  obtain ⟨e,_,_,_,ce⟩ := corridor_joined_standard_labels A B s' t' a a m ha hb
  let f : corridorJoinedGraph A B s' t' m ≃g balancedBareGraph a m := {
    __ := e
    map_rel_iff' := by
      intro i j
      change (e i≠e j ∧ 0<(positiveBarbell a a m).c (e i) (e j)) ↔
        i≠j ∧ 0<(corridorJoined A B s' t' m).c i j
      rw [←ce i j,e.injective.ne_iff] }
  change Nonempty (balancedBareGraph a (n-2*((n+1)/3)-1) ≃g G)
  rw [hi]; exact ⟨f.symm.trans iso⟩

#print axioms exists_global_kemeny_maximizer
#print axioms bare_spanning_maximizer_iso_canonical
end
end KiwiLean.S0007

````

## KiwiLean/S0007/ClusterStats.lean
SHA-256 e4aa55d49c0d6406996ebaf0328265d05731a7e2f095d93ddc253fdedfe0aaaf

````lean
import KiwiLean.S0007.HeavyClusters
import KiwiLean.S0007.QuotientMetric

/-! The canonical contraction has one vertex per heavy neighborhood cluster
and one vertex per remaining light vertex. Bounds on its spanning tree,
the sum of projected diameter errors, and missing light mass. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ)

def clusterActive (q : (heavyGraph G h).ConnectedComponent) : Prop :=
  ∃ x∈clusterFiber G h q, h≤G.degree x

def activeSize (q : (heavyGraph G h).ConnectedComponent) : ℕ := by
  classical
  exact if clusterActive G h q then (clusterFiber G h q).card else 0

def activeFlag (q : (heavyGraph G h).ConnectedComponent) : ℕ := by
  classical
  exact if clusterActive G h q then 1 else 0

lemma active_min_size (q : (heavyGraph G h).ConnectedComponent) :
    h*activeFlag G h q ≤ activeSize G h q := by
  classical
  by_cases he : clusterActive G h q
  · obtain ⟨x,hx,hh⟩ := he
    simpa [activeFlag,activeSize,show clusterActive G h q from ⟨x,hx,hh⟩] using heavy_min_fiber G h hx hh
  · simp [activeFlag,activeSize,he]

lemma fiber_diameter_allowance (hh : 0<h) (x y : V) (hxy : clusterMap G h x=clusterMap G h y) :
    G.dist x y ≤ 6*activeSize G h (clusterMap G h x)/h := by
  classical
  by_cases he : clusterActive G h (clusterMap G h x)
  · rw [activeSize,ite_eq_left he,Nat.le_div_iff_mul_le hh,Nat.mul_comm]
    exact heavy_fiber_diameter G h hxy
  · have hc := inactive_fiber_singleton G h (clusterMap G h x) (fun u hu hh ↦ he ⟨u,hu,hh⟩)
    have h := Finset.card_le_one.1 hc.le x ((mem_clusterFiber G _).2 rfl)
      y ((mem_clusterFiber G _).2 hxy.symm)
    simp [h]

variable [DecidableEq V]

/-- These integer equalities include the cases in which there are no
heavy clusters, or all the vertices belong to just one. -/
theorem contracted_counts :
    (Fintype.card (heavyGraph G h).ConnectedComponent) + (∑ q,activeSize G h q) =
      Fintype.card V + (∑ q,activeFlag G h q) ∧
    h*(∑ q,activeFlag G h q) ≤ ∑ q,activeSize G h q ∧
    (∑ q,activeSize G h q) ≤ Fintype.card V := by
  classical
  have full : ∑ q,(clusterFiber G h q).card = Fintype.card V := by
    simpa [clusterFiber] using Finset.sum_card_fiberwise_eq_card_filter univ univ (clusterMap G h)
  have one (q) : 1+activeSize G h q=(clusterFiber G h q).card+activeFlag G h q := by
    by_cases he : clusterActive G h q
    · simp [activeSize,activeFlag,he,Nat.add_comm]
    · have hq := inactive_fiber_singleton G h q (fun x hx hh ↦ he ⟨x,hx,hh⟩)
      simp [activeSize,activeFlag,he,hq]
  have sm := Finset.sum_congr (s₁:=Finset.univ) rfl fun q _ ↦ one q
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,full] at sm
  refine ⟨sm,?_,?_⟩
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q _ ↦ active_min_size G h q
  · rw [← full]; apply Finset.sum_le_sum
    intro q _
    by_cases he : clusterActive G h q <;> simp [activeSize,he]

/-- For every connected graph and positive integer h there exists a concrete
quotient spanning tree on n−s+k vertices, charging at most 6s/h total
metric error simultaneously for every pair in the original graph. -/
theorem heavy_metric_tree (hc : G.Connected) (hh : 0<h) :
    ∃ T : SimpleGraph (heavyGraph G h).ConnectedComponent,
      T.IsTree ∧ ∀ x y, h * G.dist x y ≤ h * T.dist (clusterMap G h x) (clusterMap G h y) +
        6*∑ q,activeSize G h q := by
  classical
  let f := clusterMap G h
  let a := activeSize G h
  let b := fun q ↦ 6*a q/h
  have sur : Function.Surjective f := Quot.mk_surjective
  obtain ⟨T,_,ht,hD⟩ := quotient_spanning_tree G hc f sur b (fiber_diameter_allowance G h hh)
  refine ⟨T,ht,fun x y ↦ ?_⟩
  have hb : h*(∑ q,b q) ≤ 6*∑ q,a q := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ ↦ by
      change h*(6*a q/h) ≤ 6*a q
      simpa only [Nat.mul_comm h] using (Nat.div_mul_le_self (6*a q) h)
  have hD' := Nat.mul_le_mul_left h (hD x y)
  rw [Nat.mul_add] at hD'
  exact hD'.trans (Nat.add_le_add_left hb _)

#print axioms heavy_metric_tree
#print axioms contracted_counts
end
end KiwiLean.S0007

````

## KiwiLean/S0007/ComponentResistances.lean
SHA-256 607fe3c4918fb49791414af4fdc1e888254599d805203748dd1475e5a11806b2

````lean
import KiwiLean.S0007.BridgeResistance
import KiwiLean.S0007.BridgeSeries
import KiwiLean.S0007.NetworkBounds
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The effective resistances used by the barbell formula really are
the electrical resistances of the two graph types, not abstract inputs.
On a complete graph the value off the diagonal is 2/n. On any tree it
is ordinary graph distance, by deletion of each edge in its unique path. -/
open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev completeNetwork (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] : Network V :=
  ofGraph (⊤ : SimpleGraph V) SimpleGraph.connected_top

lemma complete_L [Nonempty V] (f : V → ℝ) (i : V) :
    Cut.fullL (completeNetwork V).c f i = Fintype.card V*f i-∑ j, f j := by
  calc
    _ = ∑ j, (f i-f j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : i=j
      · subst j; simp
      · simp [completeNetwork,ofGraph,SimpleGraph.top_adj,hj]
    _ = _ := by simp [Finset.sum_sub_distrib]

/-- Every distinct pair of vertices of a unit complete graph has
effective resistance 2/n, including n=2. -/
theorem complete_resistance [Nonempty V] (s t : V) :
    resistance (completeNetwork V) s t = (if s=t then 0 else 2/(Fintype.card V:ℝ)) := by
  by_cases h : s=t
  · subst t; simp [resistance_self]
  simp only [h,↓reduceIte]
  let n := (Fintype.card V : ℝ)
  let f := fun i ↦ (Cut.cutDelta s i-Cut.cutDelta t i)/n
  have hn : n≠0 := by dsimp [n]; positivity
  have hsum : ∑ j, f j = 0 := by
    simp [f,← Finset.sum_div,Finset.sum_sub_distrib,Cut.cutDelta]
  have hl (i : V) : Cut.fullL (completeNetwork V).c f i=Cut.cutDelta s i-Cut.cutDelta t i := by
    rw [complete_L,hsum,sub_zero]
    change n*((Cut.cutDelta s i-Cut.cutDelta t i)/n)=_
    field_simp [hn]
  rw [resistance_of_unit_solution (completeNetwork V) s t f hl]
  simp [f,Cut.cutDelta,h,Ne.symm h,n]
  ring

/-- All the edges of the unique path in a tree separate its endpoints;
this realizes exactly the metric upper bound on resistance. -/
theorem tree_resistance_eq_dist (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (s t : V) :
    resistance (ofGraph G hT.connected) s t = (G.dist s t : ℝ) := by
  classical
  obtain ⟨p,hp⟩ := hT.connected.preconnected.exists_isPath s t
  let I := Fin p.edges.length
  let a := fun k : I ↦ p.getVert k.val
  let b := fun k : I ↦ p.getVert (k.val+1)
  have he (k : I) : p.edges.get k = s(a k,b k) :=
    SimpleGraph.Walk.getElem_edges (p:=p) k.isLt
  have hd : Function.Injective (fun k : I ↦ s(a k,b k)) := by
    intro k l h
    exact hp.isTrail.edges_nodup.injective_get ((he k).trans (h.trans (he l).symm))
  have hs (k : I) : ¬ (G.deleteEdges {s(a k,b k)}).Reachable s t := by
    intro hr
    obtain ⟨q,hq⟩ := G.reachable_deleteEdges_iff_exists_walk.mp hr
    have hu := (hT.isAcyclic.subsingleton_path s t).elim q.toPath ⟨p,hp⟩
    apply hq
    apply q.edges_toPath_subset_edges
    rw [hu,← he k]
    exact List.get_mem p.edges k
  have h₁ := separated_by_many_edges G hT.connected s t a b hd hs
  have h₂ : (G.dist s t : ℝ) ≤ p.length := by exact_mod_cast G.dist_le p
  apply le_antisymm (resistance_le_graph_distance G hT.connected s t)
  exact h₂.trans (by simpa only [I,Fintype.card_fin,SimpleGraph.Walk.length_edges] using h₁)


private lemma path_walk_value_bound {n : ℕ} {u v : Fin n}
    (p : (SimpleGraph.pathGraph n).Walk u v) : v.val ≤ u.val+p.length := by
  induction p with
  | nil => simp
  | @cons a b c e q ih =>
    have h := SimpleGraph.pathGraph_adj.mp e
    rw [SimpleGraph.Walk.length_cons]
    omega

private lemma path_dist_step_bound (n i : ℕ) (hi : i<n) (k : ℕ) :
    ∀ h : i+k<n, (SimpleGraph.pathGraph n).dist ⟨i,hi⟩ ⟨i+k,h⟩ ≤ k := by
  induction k with
  | zero => intro h; simp
  | succ k ih =>
    intro h
    have hik : i+k<n := by omega
    have hadj : (SimpleGraph.pathGraph n).Adj ⟨i+k,hik⟩ ⟨i+(k+1),h⟩ :=
      SimpleGraph.pathGraph_adj.mpr (.inl (by simp [Nat.add_assoc]))
    have ht := hadj.reachable.dist_triangle_right ⟨i,hi⟩
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at ht
    exact ht.trans (Nat.add_le_add_right (ih hik) 1)

/-- Integer distance along the corridor; no marking or preassigned
resistance metric occurs in the hypotheses. -/
theorem path_dist_of_le (n : ℕ) (i j : Fin (n+1)) (h : i.val ≤ j.val) :
    (SimpleGraph.pathGraph (n+1)).dist i j = j.val-i.val := by
  obtain ⟨p,hp⟩ := (SimpleGraph.connected_pathGraph_add_one n).exists_walk_length_eq_dist i j
  have hlo := path_walk_value_bound p
  let k := j.val-i.val
  have he : i.val+k=j.val := by dsimp [k]; omega
  have hhi := path_dist_step_bound (n+1) i.val i.isLt k (by rw [he]; exact j.isLt)
  have hu : (SimpleGraph.pathGraph (n+1)).dist i j ≤ k := by simpa only [he] using hhi
  dsimp only [k] at hu
  omega

/-- Electrical corridor resistance for all pairs, in the exact absolute
value form used by the barbell polynomial. -/
theorem path_resistance (n : ℕ) (i j : Fin (n+1)) :
    resistance (ofGraph (SimpleGraph.pathGraph (n+1))
      (SimpleGraph.connected_pathGraph_add_one n)) i j = |(i.val:ℝ)-(j.val:ℝ)| := by
  wlog h : i.val ≤ j.val generalizing i j
  · rw [resistance_symm,abs_sub_comm]; exact this j i (by omega)
  rw [tree_resistance_eq_dist _ (SimpleGraph.isTree_pathGraph_add_one n),
    path_dist_of_le n i j h,Nat.cast_sub h,abs_of_nonpos]
  · ring
  · exact sub_nonpos.mpr (by exact_mod_cast h)

#print axioms path_resistance

#print axioms complete_resistance
#print axioms tree_resistance_eq_dist
end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/Concentration.lean
SHA-256 052e0e77d9f7f16a4f31ccdb17ceb3c81ef0b3e3c0e08184afe7955ff01f35a3

````lean
import KiwiLean.S0007.IntegerOptimum

/-!
A quantitative, purely algebraic concentration argument for the rational
barbell objective.  In combination with the finite parameter-improvement
comparisons, this removes the asymptotic balance premise within the class of
barbells. It does not by itself identify effective resistances or establish
that arbitrary extremizing connected graphs are barbells.
-/
namespace KiwiLean.S0007

theorem mass_le_square {a : ℝ} (ha : 1 ≤ a) : mass a ≤ a^2 := by
  unfold mass
  linarith

theorem fromTerminal_nonneg {a : ℝ} (ha : 1 ≤ a) : 0 ≤ fromTerminal a := by
  unfold fromTerminal
  positivity

theorem fromTerminal_le {a : ℝ} (ha : 1 ≤ a) : fromTerminal a ≤ 2*a := by
  unfold fromTerminal
  apply (div_le_iff₀ (by linarith : 0 < a)).2
  nlinarith

theorem inside_nonneg {a : ℝ} (ha : 1 ≤ a) : 0 ≤ inside a := by
  unfold inside
  apply div_nonneg _ (by linarith)
  have he : mass a ^ 2 - a^2 - (a-1)^3 = (a-1)^2*(mass a+1) := by
    unfold mass
    ring
  rw [he]
  have hm := mass_pos a
  positivity

theorem inside_le {a : ℝ} (ha : 1 ≤ a) : inside a ≤ a*mass a := by
  unfold inside
  apply (div_le_iff₀ (by linarith : 0 < a)).2
  have hm := mass_pos a
  have hp := mul_le_mul_of_nonneg_left (mass_le_square ha) (le_of_lt hm)
  have hk : 0 ≤ (a-1)^3 := by positivity
  nlinarith [sq_nonneg a]

private theorem harmonic_mono {u v U V : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huU : u ≤ U) (hvV : v ≤ V) :
    u*v/(u+v) ≤ U*V/(U+V) := by
  have hU : 0 < U := lt_of_lt_of_le hu huU
  have hV : 0 < V := lt_of_lt_of_le hv hvV
  calc
    u*v/(u+v) ≤ U*v/(U+v) := by
      apply (div_le_div_iff₀ (by linarith : 0 < u+v) (by linarith : 0 < U+v)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr huU) (sq_nonneg v)]
    _ ≤ U*V/(U+V) := by
      apply (div_le_div_iff₀ (by linarith : 0 < U+v) (by linarith : 0 < U+V)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hvV) (sq_nonneg U)]

private theorem mass_harmonic_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    mass a * mass b/(mass a+mass b) ≤ a*b/2 := by
  have h₀ := harmonic_mono (mass_pos a) (mass_pos b) (mass_le_square ha) (mass_le_square hb)
  refine h₀.trans ?_
  apply (div_le_iff₀ (by positivity : 0 < a^2+b^2)).2
  nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ b)) (sq_nonneg (a-b))]

/-- A uniform upper estimate including the non-leading terms of (1). -/
theorem objective_upper {a b I : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hI : 0 ≤ I) :
    objective a b I ≤ I*a*b/2 + 5*(a+b+I)^2 := by
  let A := mass a
  let B := mass b
  let U := fromTerminal a
  let V := fromTerminal b
  let C := inside a
  let E := inside b
  let M := A+B+2*I
  let n := a+b+I
  have hA : 0 < A := mass_pos a
  have hB : 0 < B := mass_pos b
  have hU : 0 ≤ U := fromTerminal_nonneg ha
  have hV : 0 ≤ V := fromTerminal_nonneg hb
  have hU' : U ≤ 2*a := fromTerminal_le ha
  have hV' : V ≤ 2*b := fromTerminal_le hb
  have hC : C ≤ a*A := inside_le ha
  have hE : E ≤ b*B := inside_le hb
  have hM : 0 < M := by dsimp [M]; linarith
  have hAM : A ≤ M := by dsimp [M]; linarith
  have hBM : B ≤ M := by dsimp [M]; linarith
  have hIM : 2*I ≤ M := by dsimp [M]; linarith
  have hABM : A+B ≤ M := by dsimp [M]; linarith
  have hcross : A*B ≤ (a*b/2)*M := by
    have hh := (div_le_iff₀ (by linarith : 0 < A+B)).1 (mass_harmonic_le ha hb)
    exact hh.trans (mul_le_mul_of_nonneg_left hABM (by positivity))
  have p1 := mul_le_mul_of_nonneg_left hcross (by linarith : 0 ≤ I+1)
  have p2 : U*B ≤ (2*a)*M := calc
    U*B ≤ U*M := mul_le_mul_of_nonneg_left hBM hU
    _ ≤ (2*a)*M := mul_le_mul_of_nonneg_right hU' (le_of_lt hM)
  have p3 : V*A ≤ (2*b)*M := calc
    V*A ≤ V*M := mul_le_mul_of_nonneg_left hAM hV
    _ ≤ (2*b)*M := mul_le_mul_of_nonneg_right hV' (le_of_lt hM)
  have p4 : C ≤ a*M := hC.trans (mul_le_mul_of_nonneg_left hAM (by linarith))
  have p5 : E ≤ b*M := hE.trans (mul_le_mul_of_nonneg_left hBM (by linarith))
  have p6 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hABM hI) (by linarith : 0 ≤ I+1)
  have p7 : 2*I*(U+V) ≤ (2*a+2*b)*M := calc
    2*I*(U+V) ≤ M*(U+V) := mul_le_mul_of_nonneg_right hIM (by linarith)
    _ ≤ M*(2*a+2*b) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hM)
    _ = _ := by ring
  have p8 : (2/3:ℝ)*I*(I+1)*(I-1) ≤ (I^2/3)*M := by
    have hp := mul_le_mul_of_nonneg_left hIM (by positivity : 0 ≤ I^2/3)
    linarith only [hp, hI, show (2/3:ℝ)*I*(I+1)*(I-1) = (I^2/3)*(2*I)-(2/3)*I by ring]
  have hest :
      resistanceNumerator a b I ≤
        (I*a*b/2 + (a*b/2 + 5*(a+b) + I*(I+1) + I^2/3))*M := by
    change (I+1)*A*B + U*B + V*A + C + E +
      (A+B)*I*(I+1) + 2*I*(U+V) + (2/3)*I*(I+1)*(I-1) ≤ _
    linarith only [p1,p2,p3,p4,p5,p6,p7,p8,
      show (I+1)*A*B = (I+1)*(A*B) by ring]
  have hn : 2 ≤ n := by dsimp [n]; linarith
  have han : a ≤ n := by dsimp [n]; linarith
  have hbn : b ≤ n := by dsimp [n]; linarith
  have hIn : I ≤ n := by dsimp [n]; linarith
  have hsum : a+b ≤ n := by dsimp [n]; linarith
  have q1 : a*b ≤ n*n := calc
    a*b ≤ n*b := mul_le_mul_of_nonneg_right han (by linarith)
    _ ≤ n*n := mul_le_mul_of_nonneg_left hbn (by linarith)
  have q2 : I^2 ≤ n^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hIn) (show 0 ≤ I+n by linarith)]
  have q3 : 2*n ≤ n^2 := by nlinarith [mul_nonneg (show 0 ≤ n-2 by linarith) (show 0 ≤ n by linarith)]
  have herror : a*b/2 + 5*(a+b) + I*(I+1) + I^2/3 ≤ 5*n^2 := by
    nlinarith only [q1,q2,q3,hsum,hIn]
  change resistanceNumerator a b I / M ≤ _
  apply (div_le_iff₀ hM).2
  exact hest.trans (mul_le_mul_of_nonneg_right (by dsimp [n] at *; linarith [herror]) (le_of_lt hM))

/-- The gap in the leading term splits into the sum imbalance and difference imbalance. -/
theorem leading_gap (a b I : ℝ) :
    (a+b+I)^3/54 - I*a*b/2 =
      (a+b - 2*(a+b+I)/3)^2*(a+b+(a+b+I)/3)/8 + I*(a-b)^2/8 := by
  ring

/-- A matching lower estimate for balanced clique parameters. -/
theorem balanced_lower {k I : ℝ} (hk : 1 ≤ k) (hI : 1 ≤ I) :
    I/2*(mass k-I) ≤ objective k k I := by
  let A := mass k
  let U := fromTerminal k
  let C := inside k
  have hA : 0 < A := mass_pos k
  have hU : 0 ≤ U := fromTerminal_nonneg hk
  have hC : 0 ≤ C := inside_nonneg hk
  have hM : 0 < A+A+2*I := by positivity
  have hmain : (I/2*(A-I))*(A+A+2*I) ≤ (I+1)*A*A := by
    have p1 : 0 ≤ I*I^2 := by positivity
    have p2 : 0 ≤ A^2 := sq_nonneg A
    nlinarith only [p1,p2]
  have h₁ : 0 ≤ U*A := by positivity
  have h₂ : 0 ≤ (A+A)*I*(I+1) := by positivity
  have h₃ : 0 ≤ 2*I*(U+U) := by positivity
  have hI' : 0 ≤ I-1 := by linarith
  have h₄ : 0 ≤ (2/3:ℝ)*I*(I+1)*(I-1) := by positivity
  change _ ≤ resistanceNumerator k k I / (A+A+2*I)
  apply (le_div_iff₀ hM).2
  change _ ≤ (I+1)*A*A + U*A + U*A + C + C +
       (A+A)*I*(I+1) + 2*I*(U+U) + (2/3)*I*(I+1)*(I-1)
  linarith only [hmain,h₁,h₂,h₃,h₄,hC]


theorem balanced_lower_estimate {k I : ℝ} (hk : 1 ≤ k)
    (hI : k ≤ I) (hI2 : I ≤ k+2) :
    (k+k+I)^3/54 - (k+k+I)^2 ≤ objective k k I := by
  let n := k+k+I
  have hn : 2 ≤ n := by dsimp [n]; linarith
  have hIn : I ≤ n := by dsimp [n]; linarith
  have hsum : k+I-1 ≤ n := by dsimp [n]; linarith
  have hsq : (I-k)^2 ≤ 4 := by
    nlinarith [mul_nonneg (show 0 ≤ 2-(I-k) by linarith) (show 0 ≤ 2+(I-k) by linarith)]
  have hsz : I+8*k ≤ 4*n := by dsimp [n]; linarith
  have hgap : (I-k)^2*(I+8*k) ≤ 16*n := calc
    (I-k)^2*(I+8*k) ≤ 4*(I+8*k) := mul_le_mul_of_nonneg_right hsq (by linarith)
    _ ≤ 16*n := by linarith
  have hgapId : n^3/54 - I*k*k/2 = (I-k)^2*(I+8*k)/54 := by dsimp [n]; ring
  have herr : I*(k+I-1) ≤ n*n := calc
    I*(k+I-1) ≤ n*(k+I-1) := mul_le_mul_of_nonneg_right hIn (by linarith)
    _ ≤ n*n := mul_le_mul_of_nonneg_left hsum (by linarith)
  have hn2 : 2*n ≤ n^2 := by nlinarith [mul_nonneg (show 0 ≤ n-2 by linarith) (show 0 ≤ n by linarith)]
  have hmain := balanced_lower hk (by linarith : 1 ≤ I)
  change n^3/54 - n^2 ≤ objective k k I
  unfold mass at hmain
  nlinarith only [hgap,hgapId,herr,hn,hn2,hmain]

/-- A maximizing triple is in the finite-comparison region once the count is
sufficiently large; all estimates are explicit. -/
theorem concentrate {a b I : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hI : 0 ≤ I)
    (hn : (1000000:ℝ) ≤ a+b+I)
    (hlower : (a+b+I)^3/54-(a+b+I)^2 ≤ objective a b I) :
    4 ≤ a ∧ 4 ≤ b ∧ 4 ≤ I ∧ I+2 ≤ 2*a ∧ I+2 ≤ 2*b := by
  let n := a+b+I
  let S := a+b
  let d := S-2*n/3
  let e := a-b
  change 1000000 ≤ n at hn
  change n^3/54-n^2 ≤ objective a b I at hlower
  have hn0 : 0 < n := by linarith
  have hupper := objective_upper ha hb hI
  change objective a b I ≤ I*a*b/2+5*n^2 at hupper
  have hgap := leading_gap a b I
  change n^3/54 - I*a*b/2 = d^2*(S+n/3)/8 + I*e^2/8 at hgap
  have hsum : d^2*(S+n/3)/8+I*e^2/8 ≤ 6*n^2 := by linarith only [hgap,hupper,hlower]
  have hS : 0 ≤ S := by dsimp [S]; linarith
  have hnon1 : 0 ≤ d^2*(S+n/3)/8 := by positivity
  have hnon2 : 0 ≤ I*e^2/8 := by positivity
  have hprod := mul_le_mul_of_nonneg_left (show n/3 ≤ S+n/3 by linarith) (sq_nonneg d)
  have hdsqmul : d^2*n ≤ (144*n)*n := by nlinarith only [hprod,hsum,hnon2]
  have hdsq : d^2 ≤ 144*n := le_of_mul_le_mul_right hdsqmul hn0
  have hdsq' : d^2 ≤ (n/24)^2 := hdsq.trans (by
    nlinarith [mul_nonneg (show 0 ≤ n-82944 by linarith) (le_of_lt hn0)])
  have hda := sq_le_sq.mp hdsq'
  rw [abs_of_nonneg (show 0 ≤ n/24 by linarith)] at hda
  have hd := abs_le.mp hda
  have hI4 : n/4 ≤ I := by dsimp [d,S,n] at *; linarith [hd.1,hd.2]
  have heprod := mul_le_mul_of_nonneg_right hI4 (sq_nonneg e)
  have hesqmul : e^2*n ≤ (192*n)*n := by nlinarith only [heprod,hsum,hnon1]
  have hesq : e^2 ≤ 192*n := le_of_mul_le_mul_right hesqmul hn0
  have hesq' : e^2 ≤ (n/24)^2 := hesq.trans (by
    nlinarith [mul_nonneg (show 0 ≤ n-110592 by linarith) (le_of_lt hn0)])
  have hea := sq_le_sq.mp hesq'
  rw [abs_of_nonneg (show 0 ≤ n/24 by linarith)] at hea
  have he := abs_le.mp hea
  dsimp [d,e,S,n] at hd he hn hI4
  rcases hd with ⟨hd1,hd2⟩
  rcases he with ⟨he1,he2⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Exact optimum within the rational barbell objective for every order at
least one million.  No balance or asymptotic premise is needed. -/
theorem maximizing_parameters_eventual (a b I : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hn : 1000000 ≤ a+b+I)
    (hmax : BarbellMax a b I) :
    a = b ∧ a = (a+b+I+1)/3 := by
  let n := a+b+I
  let k := n/3
  let J := n-2*k
  have hk : 1 ≤ k := by dsimp [k,n]; omega
  have hJ : k ≤ J := by dsimp [J,k]; omega
  have hJ2 : J ≤ k+2 := by dsimp [J,k]; omega
  have heq : k+k+J = a+b+I := by dsimp [J,k,n]; omega
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hJR : (k:ℝ) ≤ J := by exact_mod_cast hJ
  have hJ2R : (J:ℝ) ≤ k+2 := by exact_mod_cast hJ2
  have heqR : (k:ℝ)+k+J = (a:ℝ)+b+I := by exact_mod_cast heq
  have he := balanced_lower_estimate hkR hJR hJ2R
  rw [heqR] at he
  have hlow := he.trans (hmax k k J (by omega) (by omega) heq)
  have haR : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hIR : (0:ℝ) ≤ I := by positivity
  have hnR : (1000000:ℝ) ≤ (a:ℝ)+b+I := by exact_mod_cast hn
  obtain ⟨ha',hb',hI',hna,hnb⟩ := concentrate haR hbR hIR hnR hlow
  exact maximizing_parameters a b I (by exact_mod_cast ha') (by exact_mod_cast hb')
    (by exact_mod_cast hI') (by exact_mod_cast hna) (by exact_mod_cast hnb) hmax

#print axioms maximizing_parameters_eventual

end KiwiLean.S0007

````

## KiwiLean/S0007/CoreExtraction.lean
SHA-256 7d9739de7c16a1fac50ee4d7cf40409d08e19a8c38f93c079608a7cb328b4750

````lean
import KiwiLean.S0007.HeavyClusters
import KiwiLean.S0007.CorridorClique
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max

/-! Move from the mass-extracted dense cells to actual cliques. The deficit
counts missing ordered slots *including self*, so no edge-set convention or
factor two is hidden in the pruning argument. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
open Electrical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def absent (C : Finset V) (x : V) := C.filter fun y ↦ ¬G.Adj x y
def commonIn (C : Finset V) (x y : V) := C.filter fun z ↦ G.Adj x z ∧ G.Adj y z
def pruned (C : Finset V) (t : ℕ) := C.filter fun x ↦ (absent G C x).card<t

omit [DecidableEq V] in
/-- The gap in squared cluster mass controls the actual missing slots
of its vertex-induced simple graph. -/
theorem missing_slots_cluster (h : ℕ) (q : (heavyGraph G h).ConnectedComponent) :
    let C := clusterFiber G h q
    (∑ x∈C, if h≤G.degree x then G.degree x else 0)+
      (∑ x∈C,(absent G C x).card) ≤ C.card^2 := by
  classical
  let C := clusterFiber G h q
  have point (x) (hx : x∈C) :
      (if h≤G.degree x then G.degree x else 0)+(absent G C x).card≤C.card := by
    have hc := Finset.card_filter_add_card_filter_not (s:=C) (G.Adj x)
    change (C.filter (G.Adj x)).card+(absent G C x).card=C.card at hc
    by_cases heavy : h≤G.degree x
    · have hset : C.filter (G.Adj x)=G.neighborFinset x := by
        ext z
        simp only [mem_filter,SimpleGraph.mem_neighborFinset]
        constructor
        · exact And.right
        · intro hz
          have hh := heavy_neighbors_in_fiber G h x heavy ((G.mem_neighborFinset _ _).2 hz)
          rw [(mem_clusterFiber G h).1 hx] at hh
          exact ⟨hh,hz⟩
      rw [hset,G.card_neighborFinset_eq_degree] at hc
      simpa only [ite_eq_left heavy] using hc.le
    · simp [heavy]; omega
  change _≤C.card^2
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _x∈C,C.card := Finset.sum_le_sum point
    _ = _ := by simp [pow_two]

omit [Fintype V] [DecidableEq V] in
theorem discarded_pruned (C : Finset V) (t : ℕ) :
    t*(C.card-(pruned G C t).card) ≤ ∑ x∈C,(absent G C x).card := by
  classical
  let P := fun x ↦ (absent G C x).card<t
  let B := C.filter fun x ↦ ¬P x
  have h := Finset.card_filter_add_card_filter_not (s:=C) P
  change (pruned G C t).card+B.card=C.card at h
  have hB : C.card-(pruned G C t).card=B.card := by omega
  rw [hB]
  calc
    _ = ∑ _x∈B,t := by simp [Nat.mul_comm]
    _ ≤ ∑ x∈B,(absent G C x).card :=
      Finset.sum_le_sum fun x hx ↦ Nat.le_of_not_gt (Finset.mem_filter.mp hx).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ Nat.zero_le _)

omit [Fintype V] in
theorem commonIn_card (C : Finset V) (x y : V) :
    C.card ≤ (commonIn G C x y).card+(absent G C x).card+(absent G C y).card := by
  classical
  let P := commonIn G C x y
  let X := absent G C x
  let Y := absent G C y
  have sub : C⊆(P∪X)∪Y := by
    intro z hz
    by_cases h : G.Adj x z
    · by_cases h' : G.Adj y z
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hz,h,h'⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨hz,h'⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hz,h⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- Extend inside the subtype of cliques containing the already proved
seed. No classification or inclusion-maximality assumption on the seed. -/
theorem extend_pruned_clique (C : Finset V) (hC : G.IsClique C) :
    ∃ A : Finset V, C⊆A ∧ G.IsClique A ∧ ∀ z∉A, ∃ y∈A, ¬G.Adj z y := by
  classical
  let F := (univ : Finset (Finset V)).filter fun U ↦ C⊆U ∧ G.IsClique U
  have hn : F.Nonempty := ⟨C,mem_filter.2 ⟨mem_univ _,Subset.rfl,hC⟩⟩
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image F Finset.card hn
  obtain ⟨hCA,cl⟩ := (mem_filter.1 hA).2
  refine ⟨A,hCA,cl,fun z hz ↦ ?_⟩
  by_contra! h
  have hcl : G.IsClique (insert z A : Finset V) := by
    rw [Finset.coe_insert]; exact cl.insert fun y hy _ ↦ h y hy
  have hin : insert z A∈F := mem_filter.2 ⟨mem_univ _,hCA.trans (subset_insert _ _),hcl⟩
  have upper := hmax (insert z A) hin
  rw [card_insert_of_notMem hz] at upper
  omega

/-- Only geometric, degree-volume, and vertex-count inputs to the clique
phase. In particular no pairwise resistance assumption survives, and
the common-neighbor set may use all vertices of the original cell. -/
theorem corridor_pruned_isClique [Nontrivial V] (hc : G.Connected) (A B E : Finset V)
    {a b : V} (p : G.Walk a b) (ha : a∈A) (hb : b∈B)
    (hmin : ∀ i∈A, ∀ j∈B,p.length≤G.dist i j)
    (hcover : ∀ v, v∈A ∨ v∈B ∨ v∈E ∨ ∃ i≤p.length, v=p.getVert i)
    (t k : ℕ) (kp : 0<k) (hs : k+2*t≤A.card)
    (i : V) (hmax : ∀ x y, randomTarget (ofGraph (G ⊔ SimpleGraph.edge x y)
      (hc.mono le_sup_left)) i≤randomTarget (ofGraph G hc) i)
    (hmargin : let N := ofGraph G hc
      let g : ℝ := ((p.length-2-2*E.card:ℕ):ℝ)
      2*(volume N+2)^2 < (k:ℝ)^2*(2*g*massOn (degreeMass N) B-2*randomTarget N i)) :
    G.IsClique (pruned G A t) := by
  intro x hx y hy hxy
  obtain ⟨xA,hx'⟩ := Finset.mem_filter.1 (show x∈pruned G A t from hx)
  obtain ⟨yA,hy'⟩ := Finset.mem_filter.1 (show y∈pruned G A t from hy)
  let C := commonIn G A x y
  have big : k≤C.card := by have := commonIn_card G A x y; dsimp only [C]; omega
  have ne : C.Nonempty := Finset.card_pos.mp (kp.trans_le big)
  let N := ofGraph G hc
  let g : ℝ := ((p.length-2-2*E.card:ℕ):ℝ)
  let margin := 2*g*massOn (degreeMass N) B-2*randomTarget N i
  change 2*(volume N+2)^2 < (k:ℝ)^2*margin at hmargin
  have mpos : 0≤margin := by
    by_contra! h
    have t' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (k:ℝ)) h.le
    nlinarith only [hmargin,t',sq_nonneg (volume N+2)]
  apply force_corridor_edge G hc A B E C (s:=x) (t:=y) p ha hb xA yA hmin hcover i (hmax x y) hxy ne
    (fun z hz ↦ (Finset.mem_filter.1 hz).2.1) (fun z hz ↦ (Finset.mem_filter.1 hz).2.2)
  simpa only [SimpleGraph.dist_self,Nat.cast_zero,sub_zero] using hmargin.trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg k)
      (by exact_mod_cast big : (k:ℝ)≤C.card) 2) mpos)

#print axioms missing_slots_cluster
#print axioms corridor_pruned_isClique
end
end KiwiLean.S0007

````

## KiwiLean/S0007/CorridorActualIsometry.lean
SHA-256 f3c57cd171e7b3bd7536291fad169cf3db41694c7a2a9b18114a5d153eb0803d

````lean
import KiwiLean.S0007.CorridorActualPartition
import KiwiLean.S0007.CorridorRelabel
import KiwiLean.S0007.ComponentResistances
import KiwiLean.S0007.BridgeInsertion

/-! Concrete coordinate labels for the old core, including every individual
interior path point. The map is a genuine bijection, not a dimension/cardinality
argument. The first-bridge network agrees on every old pair of vertices. -/
namespace KiwiLean.S0007
open Finset Electrical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}

/-- The actual labels used by the joined barbell network. -/
def corridorLabel (A B : Finset V) (p : G.Walk s t) (m : ℕ) : ((A⊕Fin (m+1))⊕B)→V :=
  Sum.elim (Sum.elim Subtype.val (fun j ↦ p.getVert (j.val+1))) Subtype.val

/-- The interior labels are the actual path vertices; the two ends retain
their actual vertex identities. Omitted labels are untouched. -/
theorem corridor_label_bijections (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) :
    let U := (A∪corridorInterior p)∪B
    let L := (A⊕Fin (m+1))⊕B
    ∃ (old : L ≃ U) (all : (L⊕{v : V // v∉U}) ≃ V),
      (∀ i,(old i : V)=corridorLabel A B p m i) ∧
      (∀ i,all (.inl i)=corridorLabel A B p m i) ∧ ∀ z,all (.inr z)=z.val := by
  classical
  let I := corridorInterior p
  let U := (A∪I)∪B
  obtain ⟨ab,hI,_,_⟩ := actual_corridor_partition A B p hs ht hmin (by omega)
  have ai : Disjoint A I := by
    apply Finset.disjoint_left.mpr
    intro x hxa hxi
    exact Finset.disjoint_left.mp hI (mem_union_left _ hxa) hxi
  have aib : Disjoint (A∪I) B := by
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    rcases mem_union.mp hxa with h|h
    · exact Finset.disjoint_left.mp ab h hxb
    · exact Finset.disjoint_left.mp hI (mem_union_right _ hxb) h
  have path := p.isPath_of_length_eq_dist (le_antisymm (hmin s hs t ht) (G.dist_le p))
  let mid (j : Fin (m+1)) : I := ⟨p.getVert (j.val+1),(mem_corridorInterior p _).mpr
    ⟨j.val+1,by omega,by have := j.isLt; omega,rfl⟩⟩
  have inj : Function.Injective mid := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have he := congrArg Subtype.val h
    have d : i.val+1=j.val+1 := path.getVert_injOn (show i.val+1≤p.length by omega) (show j.val+1≤p.length by omega) he
    apply Fin.ext; omega
  have sur : Function.Surjective mid := by
    intro z
    obtain ⟨i,hi,hi',he⟩ := (mem_corridorInterior p z).mp z.property
    let j : Fin (m+1) := ⟨i-1,by omega⟩
    refine ⟨j,Subtype.ext ?_⟩
    change p.getVert (i-1+1)=z.val
    rw [show i-1+1=i by omega]; exact he.symm
  let M := Equiv.ofBijective mid ⟨inj,sur⟩
  let F := ((Equiv.refl A).sumCongr M).trans (Equiv.Finset.union A I ai)
  let old := (F.sumCongr (Equiv.refl B)).trans (Equiv.Finset.union (A∪I) B aib)
  let all := (old.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (fun v : V ↦ v∈U))
  have coeold (i) : (old i : V)=corridorLabel A B p m i := by
    rcases i with (a|j)|b <;> rfl
  exact ⟨old,all,coeold,fun i ↦ coeold i,fun _ ↦ rfl⟩

omit [Fintype V] [DecidableEq V] in
private lemma core_left {A B : Finset V} (hA : G.IsClique (A : Set V)) (p : G.Walk s t) (a b : A) :
    (corridorSupportGraph A B p).Adj a b ↔ a≠b := by
  constructor
  · intro h eq; subst b; exact h.1.ne rfl
  · intro h
    have ne : a.val≠b.val := fun e ↦ h (Subtype.ext e)
    exact ⟨hA a.property b.property ne,Or.inl ⟨a.property,b.property⟩⟩

omit [Fintype V] [DecidableEq V] in
private lemma core_right {A B : Finset V} (hB : G.IsClique (B : Set V)) (p : G.Walk s t) (a b : B) :
    (corridorSupportGraph A B p).Adj a b ↔ a≠b := by
  constructor
  · intro h eq; subst b; exact h.1.ne rfl
  · intro h
    have ne : a.val≠b.val := fun e ↦ h (Subtype.ext e)
    exact ⟨hB a.property b.property ne,Or.inr (Or.inl ⟨a.property,b.property⟩)⟩

omit [Fintype V] in
/-- Exact adjacency across the left and right bridge (not merely inclusion
for Rayleigh). In the middle we recover exactly the real path graph. -/
theorem corridor_core_adjacencies (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) :
    let H := corridorSupportGraph A B p
    let P (i : Fin (m+1)) := p.getVert (i.val+1)
    (∀ a∈A,∀ b∈B,¬H.Adj a b) ∧
    (∀ a∈A,∀ i : Fin (m+1),H.Adj a (P i) ↔ a=s ∧ i=0) ∧
    (∀ b∈B,∀ i : Fin (m+1),H.Adj (P i) b ↔ i=Fin.last m ∧ b=t) ∧
    (∀ i j : Fin (m+1), H.Adj (P i) (P j) ↔ (SimpleGraph.pathGraph (m+1)).Adj i j) := by
  classical
  let H := corridorSupportGraph A B p
  let P (i : Fin (m+1)) := p.getVert (i.val+1)
  have hp := le_antisymm (hmin s hs t ht) (G.dist_le p)
  have path := (p.isPath_of_length_eq_dist hp).getVert_injOn
  have ineq {i j : ℕ} (hi : i≤p.length) (hj : j≤p.length) (e : p.getVert i=p.getVert j) : i=j :=
    path hi hj e
  have lpos {j : ℕ} (hj : j≤p.length) (ha : p.getVert j∈A) : j=0 := by
    have h := (hmin _ ha t ht).trans (G.dist_le (p.drop j))
    rw [SimpleGraph.Walk.drop_length] at h; omega
  have rpos {j : ℕ} (hj : j≤p.length) (hb : p.getVert j∈B) : j=p.length := by
    have h := (hmin s hs _ hb).trans (G.dist_le (p.take j))
    rw [SimpleGraph.Walk.take_length] at h; omega
  have middleA (i : Fin (m+1)) : P i∉A := by
    intro h
    have hi := i.isLt
    have h' := lpos (j:=i.val+1) (by omega) h
    omega
  have middleB (i : Fin (m+1)) : P i∉B := by
    intro h
    have hi := i.isLt
    have h' := rpos (j:=i.val+1) (by omega) h
    omega
  have step (i : ℕ) (hi : i<p.length) : H.Adj (p.getVert i) (p.getVert (i+1)) :=
    ⟨p.adj_getVert_succ hi,Or.inr (Or.inr ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha b hb he
    have h := hmin a ha b hb
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr he.1] at h; omega
  · intro a ha i
    have hi := i.isLt
    constructor
    · intro he
      rcases he.2 with h|h|⟨j,hj,h|h⟩
      · exact False.elim (middleA i h.2)
      · exact False.elim (middleB i h.2)
      · have hk := lpos hj.le (h.1 ▸ ha)
        have e := ineq (i:=i.val+1) (j:=j+1) (by omega) (by omega) h.2
        exact ⟨by simpa only [hk,SimpleGraph.Walk.getVert_zero] using h.1,by apply Fin.ext; change _=0;omega⟩
      · have hk := lpos (j:=j+1) (by omega) (h.2 ▸ ha)
        omega
    · rintro ⟨rfl,rfl⟩
      simpa only [P,Fin.val_zero,Nat.zero_add,SimpleGraph.Walk.getVert_zero] using step 0 (by omega)
  · intro b hb i
    have hi := i.isLt
    constructor
    · intro he
      rcases he.2 with h|h|⟨j,hj,h|h⟩
      · exact False.elim (middleA i h.1)
      · exact False.elim (middleB i h.1)
      · have hk := rpos (j:=j+1) (by omega) (h.2 ▸ hb)
        have e := ineq (i:=i.val+1) (j:=j) (by omega) hj.le h.1
        exact ⟨by apply Fin.ext;change _=m;omega,
          by simpa only [hk,SimpleGraph.Walk.getVert_length] using h.2⟩
      · have hk := rpos hj.le (h.1 ▸ hb)
        omega
    · rintro ⟨rfl,rfl⟩
      have h := step (m+1) (by omega)
      simpa only [P,Fin.val_last,show m+1+1=p.length by omega,SimpleGraph.Walk.getVert_length] using h
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    rw [SimpleGraph.pathGraph_adj]
    constructor
    · intro h
      have a := shortest_no_chord p hp (i.val+1) (j.val+1) (by omega) h.1
      have b := shortest_no_chord p hp (j.val+1) (i.val+1) (by omega) h.1.symm
      have n : i.val≠j.val := by
        intro e
        exact h.1.ne (congrArg (fun z : ℕ ↦ p.getVert (z+1)) e)
      omega
    · rintro (e|e)
      · have h := step (i.val+1) (by omega)
        change H.Adj (p.getVert (i.val+1)) (p.getVert (j.val+1))
        rwa [show i.val+1+1=j.val+1 by omega] at h
      · have h := (step (j.val+1) (by omega)).symm
        change H.Adj (p.getVert (i.val+1)) (p.getVert (j.val+1))
        rwa [show j.val+1+1=i.val+1 by omega] at h

section Conductance
variable {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]
private lemma joinLL (N : Network X) (K : Network Y) (a : X) (b : Y) (i j : X) :
    (unitJoin N K a b).c (.inl i) (.inl j)=N.c i j := rfl
private lemma joinRR (N : Network X) (K : Network Y) (a : X) (b : Y) (i j : Y) :
    (unitJoin N K a b).c (.inr i) (.inr j)=K.c i j := rfl
private lemma joinLR (N : Network X) (K : Network Y) (a : X) (b : Y) (i : X) (j : Y) :
    (unitJoin N K a b).c (.inl i) (.inr j)=if i=a ∧ j=b then 1 else 0 := rfl
private lemma joinRL (N : Network X) (K : Network Y) (a : X) (b : Y) (i : Y) (j : X) :
    (unitJoin N K a b).c (.inr i) (.inl j)=if i=b ∧ j=a then 1 else 0 := rfl

/-- The two-parenthesization switch is literal equality of every
conductance: useful for applying first-bridge certificates and the native
left-parenthesized joined barbell objective to the same actual graph. -/
theorem first_bridge_rebracket (A : Network X) (P : Network Y) (B : Network Z)
    (a : X) (u v : Y) (b : Z) (i j : X⊕(Y⊕Z)) :
    (unitJoin A (unitJoin P B v b) a (.inl u)).c i j =
      (insertMiddle A B P a b u v).c ((Equiv.sumAssoc X Y Z).symm i) ((Equiv.sumAssoc X Y Z).symm j) := by
  rcases i with i|(i|i) <;> rcases j with j|(j|j) <;>
    simp [insertMiddle,joinLL,joinRR,joinLR,joinRL]
end Conductance

/-- Subtype clique network with an explicit vertex to cover nonemptiness. -/
noncomputable def occupiedClique (S : Finset V) (x : S) : Network S := by
  let : Nonempty S := ⟨x⟩
  exact completeNetwork S

omit [Fintype V] in
private lemma occupiedClique_c (S : Finset V) (x i j : S) :
    (occupiedClique S x).c i j = if i≠j then 1 else 0 := rfl

abbrev corridorMiddle (m : ℕ) := ofGraph (SimpleGraph.pathGraph (m+1)) (SimpleGraph.connected_pathGraph_add_one m)

/-- The two clique vertex types are exactly the original sets, and each
of the m+1 middle indices is an actual distinct internal path vertex. -/
noncomputable def corridorJoined (A B : Finset V) (a : A) (b : B) (m : ℕ) :=
  insertMiddle (occupiedClique A a) (occupiedClique B b) (corridorMiddle m) a b 0 (Fin.last m)

omit [Fintype V] in
/-- Every conductance of the bare joined network is exactly the corresponding
actual edge indicator on the original graph; there are no extra assumptions
on ignored terminal attachments or omitted vertices. -/
theorem corridor_joined_conductance (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (i j : (A⊕Fin (m+1))⊕B) :
    (corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m).c i j =
      if (corridorSupportGraph A B p).Adj (corridorLabel A B p m i) (corridorLabel A B p m j) then 1 else 0 := by
  classical
  let H := corridorSupportGraph A B p
  let P (i : Fin (m+1)) := p.getVert (i.val+1)
  obtain ⟨noAB,al,br,md⟩ := corridor_core_adjacencies A B p hs ht hmin m hD
  have la (a : A) (j : Fin (m+1)) : H.Adj (P j) a ↔ j=0 ∧ a=⟨s,hs⟩ := by
    rw [H.adj_comm,al a a.property]
    simp only [Subtype.ext_iff]; exact and_comm
  have ar (a : A) (j : Fin (m+1)) : H.Adj a (P j) ↔ a=⟨s,hs⟩ ∧ j=0 := by
    simpa only [Subtype.ext_iff] using al a a.property j
  have rb (b : B) (j : Fin (m+1)) : H.Adj b (P j) ↔ b=⟨t,ht⟩ ∧ j=Fin.last m := by
    rw [H.adj_comm,br b b.property]
    simp only [Subtype.ext_iff]; exact and_comm
  have fr (b : B) (j : Fin (m+1)) : H.Adj (P j) b ↔ j=Fin.last m ∧ b=⟨t,ht⟩ := by
    simpa only [Subtype.ext_iff] using br b b.property j
  have noBA (b : B) (a : A) : ¬ H.Adj b a := fun e ↦ noAB a a.property b b.property e.symm
  have middle (j k : Fin (m+1)) : (corridorMiddle m).c j k = if H.Adj (P j) (P k) then 1 else 0 := by
    change (if (SimpleGraph.pathGraph (m+1)).Adj j k then (1:ℝ) else 0)=_
    have hi : H.Adj (P j) (P k) ↔ (SimpleGraph.pathGraph (m+1)).Adj j k := md j k
    by_cases h : (SimpleGraph.pathGraph (m+1)).Adj j k
    · simp [h,hi.mpr h]
    · have hnot : ¬ H.Adj (P j) (P k) := fun hh ↦ h (hi.mp hh)
      simp only [ite_eq_right h,ite_eq_right hnot]
  rcases i with (i|i)|i <;> rcases j with (j|j)|j
  · change (occupiedClique A ⟨s,hs⟩).c i j=if H.Adj i j then 1 else 0
    have hh : H.Adj i j ↔ i≠j := core_left hsC p i j
    simp only [occupiedClique_c,hh]
  · change (if i=⟨s,hs⟩ ∧ j=0 then (1:ℝ) else 0)=if H.Adj i (P j) then 1 else 0
    simp only [ar]
  · simp [corridorJoined,insertMiddle,joinLR,corridorLabel,noAB i i.property j j.property]
  · change (if i=0 ∧ j=⟨s,hs⟩ then (1:ℝ) else 0)=if H.Adj (P i) j then 1 else 0
    simp only [la]
  · exact middle i j
  · change (if (Sum.inr i : A⊕Fin (m+1))=Sum.inr (Fin.last m) ∧ j=⟨t,ht⟩ then (1:ℝ) else 0)=
      if H.Adj (P i) j then 1 else 0
    simp only [Sum.inr.injEq,fr]
  · change (if i=⟨t,ht⟩ ∧ (Sum.inl j : A⊕Fin (m+1))=Sum.inr (Fin.last m) then (1:ℝ) else 0)=
      if H.Adj i j then 1 else 0
    simp [noBA i j]
  · change (if i=⟨t,ht⟩ ∧ (Sum.inr j : A⊕Fin (m+1))=Sum.inr (Fin.last m) then (1:ℝ) else 0)=
      if H.Adj i (P j) then 1 else 0
    simp only [Sum.inr.injEq,rb]
  · change (occupiedClique B ⟨t,ht⟩).c i j=if H.Adj i j then 1 else 0
    have hh : H.Adj i j ↔ i≠j := core_right htC p i j
    simp only [occupiedClique_c,hh]

/-- The bijection extends to *all* original vertices, with uncovered
vertices represented by themselves. Old first-edge conductances pull back
exactly from H and monotonically from G. -/
theorem actual_first_edge_retyping [DecidableRel G.Adj] (A B : Finset V) (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) :
    let U := (A∪corridorInterior p)∪B
    let L := A⊕(Fin (m+1)⊕B)
    let J := unitJoin (occupiedClique A ⟨s,hs⟩)
      (unitJoin (corridorMiddle m) (occupiedClique B ⟨t,ht⟩) (Fin.last m) ⟨t,ht⟩)
      ⟨s,hs⟩ (.inl 0)
    ∃ e : (L⊕{v : V // v∉U})≃V,
      (∀ z,e (.inr z)=z.val) ∧ (∀ i j,J.c i j=
        if (corridorSupportGraph A B p).Adj (e (.inl i)) (e (.inl j)) then 1 else 0) ∧
      ∀ i j, J.c i j ≤ (if G.Adj (e (.inl i)) (e (.inl j)) then 1 else 0) := by
  obtain ⟨_,all,_,hall,ho⟩ := corridor_label_bijections A B p hs ht hmin m hD
  let e := (((Equiv.sumAssoc A (Fin (m+1)) B).symm).sumCongr (Equiv.refl _)).trans all
  let J := unitJoin (occupiedClique A ⟨s,hs⟩)
    (unitJoin (corridorMiddle m) (occupiedClique B ⟨t,ht⟩) (Fin.last m) ⟨t,ht⟩)
    ⟨s,hs⟩ (.inl 0)
  have exactC (i j) : J.c i j=if (corridorSupportGraph A B p).Adj (e (.inl i)) (e (.inl j)) then 1 else 0 := by
    change J.c i j=if (corridorSupportGraph A B p).Adj
      (all (.inl ((Equiv.sumAssoc A (Fin (m+1)) B).symm i)))
      (all (.inl ((Equiv.sumAssoc A (Fin (m+1)) B).symm j))) then 1 else 0
    rw [hall,hall]
    exact (first_bridge_rebracket _ _ _ _ _ _ _ i j).trans
      (corridor_joined_conductance A B p hs ht hsC htC hmin m hD _ _)
  refine ⟨e,ho,exactC,fun i j ↦ ?_⟩
  rw [exactC]
  by_cases hh : (corridorSupportGraph A B p).Adj (e (.inl i)) (e (.inl j))
  · have raw := (corridorSupportGraph_le A B p) hh
    simp [hh,raw]
  · simp only [ite_eq_right hh]
    split <;> norm_num

/-- A concrete model graph, whose edges are exactly the positive
conductance pairs of the joined complete/path/complete unit network. -/
noncomputable def corridorJoinedGraph (A B : Finset V) (a : A) (b : B) (m : ℕ) :
    SimpleGraph ((A⊕Fin (m+1))⊕B) where
  Adj i j := i≠j ∧ 0<(corridorJoined A B a b m).c i j
  symm := ⟨fun i j h ↦ ⟨h.1.symm,(corridorJoined A B a b m).symm i j ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- If the corridor spans and the switch has eliminated extra edges, the
*original graph* is isomorphic to the concrete joined barbell, with every
path vertex sent to the specified geodesic position. The actual Kemeny
values agree at every choice of starting vertex. -/
theorem actual_spanning_barbell_isomorphism [Nontrivial V] [DecidableRel G.Adj]
    (hG : G.Connected) (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (hU : (A∪corridorInterior p)∪B=univ) (hcov : G=corridorSupportGraph A B p) :
    ∃ e : corridorJoinedGraph A B ⟨s,hs⟩ ⟨t,ht⟩ m ≃g G,
      (∀ i,e i=corridorLabel A B p m i) ∧
      ∀ i j,randomTarget (corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m) i=randomTarget (ofGraph G hG) j := by
  classical
  let U := (A∪corridorInterior p)∪B
  let J := corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m
  let L := (A⊕Fin (m+1))⊕B
  let : Nontrivial L := ⟨⟨.inl (.inl ⟨s,hs⟩),.inr ⟨t,ht⟩,by simp⟩⟩
  obtain ⟨old,_,hold,_,_⟩ := corridor_label_bijections A B p hs ht hmin m hD
  have sur : Function.Surjective (Subtype.val : U→V) := by
    intro x
    exact ⟨⟨x,by change x∈(A∪corridorInterior p)∪B;rw [hU];exact mem_univ _⟩,rfl⟩
  let e := old.trans (Equiv.ofBijective (Subtype.val : U→V) ⟨Subtype.val_injective,sur⟩)
  have points (i) : e i=corridorLabel A B p m i := hold i
  have cs (i j) : J.c i j=if G.Adj (e i) (e j) then 1 else 0 := by
    rw [points,points]
    have he := corridor_joined_conductance A B p hs ht hsC htC hmin m hD i j
    by_cases h : G.Adj (corridorLabel A B p m i) (corridorLabel A B p m j)
    · have h' : (corridorSupportGraph A B p).Adj _ _ := hcov.le h
      simpa only [ite_eq_left h,ite_eq_left h'] using he
    · have h' : ¬(corridorSupportGraph A B p).Adj _ _ := fun hh ↦ h ((corridorSupportGraph_le A B p) hh)
      simpa only [ite_eq_right h,ite_eq_right h'] using he
  let iso : corridorJoinedGraph A B ⟨s,hs⟩ ⟨t,ht⟩ m ≃g G := {
    __ := e
    map_rel_iff' := by
      intro i j
      change G.Adj (e i) (e j) ↔ i≠j ∧ 0<J.c i j
      rw [cs]
      by_cases h : G.Adj (e i) (e j)
      · have d : i≠j := fun eq ↦ h.ne (congrArg e eq)
        simp [h,d]
      · simp [h] }
  exact ⟨iso,points,randomTarget_equiv_conductance J (ofGraph G hG) e cs⟩

omit [Fintype V] in
/-- Transferring the actual clique vertex types to the original paper's
Fin-cardinal barbell, preserving the designated ports (not a cardinality-
only equality). The target is definitionally `positiveBarbell a b m`. -/
theorem corridor_joined_standard_labels (A B : Finset V) (s : A) (t : B) (a b m : ℕ)
    (ha : A.card=a+1) (hb : B.card=b+1) :
    let J := insertMiddle (completeNetwork (Fin (a+1))) (completeNetwork (Fin (b+1)))
      (corridorMiddle m) 0 0 0 (Fin.last m)
    ∃ e : ((A⊕Fin (m+1))⊕B) ≃ ((Fin (a+1)⊕Fin (m+1))⊕Fin (b+1)),
      e (.inl (.inl s))=.inl (.inl 0) ∧ e (.inr t)=.inr 0 ∧
      (∀ j,e (.inl (.inr j))=.inl (.inr j)) ∧
      ∀ i j,(corridorJoined A B s t m).c i j=J.c (e i) (e j) := by
  classical
  let ea₀ := Finset.equivFinOfCardEq (s:=A) ha
  let eb₀ := Finset.equivFinOfCardEq (s:=B) hb
  let ea := ea₀.trans (Equiv.swap (ea₀ s) 0)
  let eb := eb₀.trans (Equiv.swap (eb₀ t) 0)
  have ea0 : ea s=0 := by simp [ea]
  have eb0 : eb t=0 := by simp [eb]
  have ea_iff (i) : ea i=0 ↔ i=s := by rw [←ea0,ea.injective.eq_iff]
  have eb_iff (i) : eb i=0 ↔ i=t := by rw [←eb0,eb.injective.eq_iff]
  let e := (ea.sumCongr (Equiv.refl (Fin (m+1)))).sumCongr eb
  refine ⟨e,by simp [e,ea0],by simp [e,eb0],fun _ ↦ rfl,?_⟩
  have comp {q : ℕ} (i j : Fin (q+1)) : (completeNetwork (Fin (q+1))).c i j=
      if i≠j then 1 else 0 := rfl
  rintro ((i|i)|i) ((j|j)|j) <;>
    simp [corridorJoined,insertMiddle,e,joinLL,joinRR,joinLR,joinRL,occupiedClique_c,comp,ea_iff,eb_iff]

/-- The nonspanning case in the literal input type of
`exists_winning_simple_corridor`: m+1 middle vertices, r+1 omitted labels.
Only the omitted vertices are enumerated arbitrarily; every old graph label
and every old conductance are unchanged. -/
theorem actual_first_edge_finite_omissions [DecidableRel G.Adj] (A B : Finset V) (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m r : ℕ) (hD : p.length=m+2)
    (hr : ((A∪corridorInterior p)∪B)ᶜ.card=r+1) :
    let L := A⊕(Fin (m+1)⊕B)
    let J := unitJoin (occupiedClique A ⟨s,hs⟩)
      (unitJoin (corridorMiddle m) (occupiedClique B ⟨t,ht⟩) (Fin.last m) ⟨t,ht⟩)
      ⟨s,hs⟩ (.inl 0)
    ∃ e : (L⊕Fin (r+1))≃V,
      (∀ i j,J.c i j=if (corridorSupportGraph A B p).Adj (e (.inl i)) (e (.inl j)) then 1 else 0) ∧
      ∀ i j, J.c i j ≤ (if (G.comap e).Adj (.inl i) (.inl j) then 1 else 0) := by
  classical
  let U := (A∪corridorInterior p)∪B
  obtain ⟨e,_,hcore,hG⟩ := actual_first_edge_retyping A B p hs ht hsC htC hmin m hD
  have card : Fintype.card {v : V // v∉U}=r+1 := by
    rw [Fintype.card_subtype_compl (fun v : V ↦ v∈U),Fintype.card_coe]
    exact (Finset.card_compl U).symm.trans hr
  let f := ((Equiv.refl _).sumCongr (Fintype.equivFinOfCardEq card).symm).trans e
  exact ⟨f,hcore,hG⟩

#print axioms actual_first_edge_finite_omissions
#print axioms corridor_label_bijections
#print axioms corridor_core_adjacencies
#print axioms first_bridge_rebracket
#print axioms corridor_joined_conductance
#print axioms actual_first_edge_retyping
#print axioms actual_spanning_barbell_isomorphism
#print axioms corridor_joined_standard_labels
end KiwiLean.S0007

````

## KiwiLean/S0007/CorridorActualPartition.lean
SHA-256 9418e49c5b2df1339af641b5df9b9eecf12c79bdeae0f5ab9c001c83c0e8fc6b

````lean
import KiwiLean.S0007.CorridorGeometry
import KiwiLean.S0007.CorridorDegreeBudget

/-! Partition and degree estimate on the actual maximizing-graph vertex
type. The support graph deliberately retains the specified terminal
attachments only: it is not the graph induced by the old vertices. -/
namespace KiwiLean.S0007
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}

noncomputable def corridorInterior (p : G.Walk s t) : Finset V :=
  (range (p.length-1)).image (fun i ↦ p.getVert (i+1))

omit [Fintype V] in
@[simp] lemma mem_corridorInterior (p : G.Walk s t) (x : V) :
    x∈corridorInterior p ↔ ∃ i : ℕ, 0 < i ∧ i < p.length ∧ x = p.getVert i := by
  simp only [corridorInterior,mem_image,mem_range]
  constructor
  · rintro ⟨i,h,he⟩
    exact ⟨i+1,by omega,by omega,he.symm⟩
  · rintro ⟨i,hi,hi',he⟩
    refine ⟨i-1,by omega,?_⟩
    rw [show i-1+1=i by omega]; exact he.symm

private def walkLink (p : G.Walk s t) (x y : V) : Prop :=
  ∃ i<p.length, (x=p.getVert i ∧ y=p.getVert (i+1)) ∨ (y=p.getVert i ∧ x=p.getVert (i+1))

/-- The selected clique edges and the actual consecutive edges of p; all
other vertices are isolated. When A,B are cliques, this is the bare core. -/
def corridorSupportGraph (A B : Finset V) (p : G.Walk s t) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B) ∨ walkLink p x y)
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm,?_⟩
    rcases h.2 with h|h|⟨i,hi,h⟩
    · exact Or.inl ⟨h.2,h.1⟩
    · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
    · exact Or.inr (Or.inr ⟨i,hi,h.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

noncomputable instance corridorSupportDec (A B : Finset V) (p : G.Walk s t) :
    DecidableRel (corridorSupportGraph A B p).Adj := fun _ _ ↦ Classical.propDecidable _

omit [Fintype V] [DecidableEq V] in
lemma corridorSupportGraph_le (A B : Finset V) (p : G.Walk s t) :
    corridorSupportGraph A B p≤G := fun _ _ h ↦ h.1

omit [Fintype V] in
/-- Every old-old extra edge really is an attachment at the first or the
last internal path vertex. Geodesicity alone rules out all other cases. -/
theorem actual_extra_contacts (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (hD : 3≤p.length)
    {x y : V} (hx : x∈(A∪B)∪corridorInterior p) (hy : y∈(A∪B)∪corridorInterior p)
    (he : (corridorResidual G (corridorSupportGraph A B p)).Adj x y) :
    (x∈A ∧ y=p.getVert 1) ∨ (x∈B ∧ y=p.getVert (p.length-1)) ∨
    (y∈A ∧ x=p.getVert 1) ∨ (y∈B ∧ x=p.getVert (p.length-1)) := by
  have hp : p.length=G.dist s t := le_antisymm (hmin s hs t ht) (G.dist_le p)
  have hs' (a) (ha : a∈A) (b) (hb : b∈B) (v : G.Walk a b) : p.length≤v.length :=
    (hmin a ha b hb).trans (G.dist_le v)
  let U := (A∪B)∪corridorInterior p
  let R := corridorResidual G (corridorSupportGraph A B p)
  have left {i j : V} (hia : i∈A) (hju : j∈U) (e : R.Adj i j) : j=p.getVert 1 := by
    change G.Adj i j ∧ ¬(corridorSupportGraph A B p).Adj i j at e
    rcases mem_union.mp hju with h|h
    · rcases mem_union.mp h with h|h
      · exact False.elim (e.2 ⟨e.1,Or.inl ⟨hia,h⟩⟩)
      · have d := hmin i hia j h
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr e.1] at d
        omega
    · obtain ⟨v,hv,hv',rfl⟩ := (mem_corridorInterior p j).mp h
      have d := (cluster_corridor_attachments A B p hs ht hs' v hv'.le).1 i hia e.1
      rw [show v=1 by omega]
  have right {i j : V} (hib : i∈B) (hju : j∈U) (e : R.Adj i j) : j=p.getVert (p.length-1) := by
    change G.Adj i j ∧ ¬(corridorSupportGraph A B p).Adj i j at e
    rcases mem_union.mp hju with h|h
    · rcases mem_union.mp h with h|h
      · have d := hmin j h i hib
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr e.1.symm] at d
        omega
      · exact False.elim (e.2 ⟨e.1,Or.inr (Or.inl ⟨hib,h⟩)⟩)
    · obtain ⟨v,hv,hv',rfl⟩ := (mem_corridorInterior p j).mp h
      have d := (cluster_corridor_attachments A B p hs ht hs' v hv'.le).2 i hib e.1
      rw [show v=p.length-1 by omega]
  have interior {i j : ℕ} (hi : i<p.length) (hj : j<p.length)
      (e : G.Adj (p.getVert i) (p.getVert j)) : walkLink p (p.getVert i) (p.getVert j) := by
    have ji := shortest_no_chord p hp i j hj.le e
    have ij := shortest_no_chord p hp j i hi.le e.symm
    have ne : i≠j := by rintro rfl; exact e.ne rfl
    rcases (show j=i+1 ∨ i=j+1 by omega) with h|h
    · exact ⟨i,hi,Or.inl ⟨rfl,congrArg p.getVert h⟩⟩
    · exact ⟨j,hj,Or.inr ⟨rfl,congrArg p.getVert h⟩⟩
  rcases mem_union.mp hx with hx'|hx'
  · rcases mem_union.mp hx' with h|h
    · exact Or.inl ⟨h,left h hy he⟩
    · exact Or.inr (Or.inl ⟨h,right h hy he⟩)
  · rcases mem_union.mp hy with hy'|hy'
    · rcases mem_union.mp hy' with h|h
      · exact Or.inr (Or.inr (Or.inl ⟨h,left h hx he.symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h,right h hx he.symm⟩))
    · obtain ⟨i,_,hi,rfl⟩ := (mem_corridorInterior p x).mp hx'
      obtain ⟨j,_,hj,rfl⟩ := (mem_corridorInterior p y).mp hy'
      exact False.elim (he.2 ⟨he.1,Or.inr (Or.inr (interior hi hj he.1))⟩)

/-- A shortest corridor partitions the vertex set into both ends, its
D−1 interior vertices, and the literal complement. -/
theorem actual_corridor_partition (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (hD : 0<p.length) :
    let I := corridorInterior p
    let U := (A∪B)∪I
    Disjoint A B ∧ Disjoint (A∪B) I ∧ I.card=p.length-1 ∧
      Uᶜ.card+A.card+B.card+(p.length-1)=Fintype.card V := by
  classical
  let I := corridorInterior p
  let U := (A∪B)∪I
  have ab : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb ↦ by
    have h := hmin _ ha _ hb
    rw [G.dist_self] at h; omega
  have ib : Disjoint (A∪B) I := by
    apply Finset.disjoint_left.mpr
    intro x hx hxi
    obtain ⟨i,hi,hD',rfl⟩ := (mem_corridorInterior p x).mp hxi
    rcases mem_union.mp hx with h|h
    · have a := (hmin _ h _ ht).trans (G.dist_le (p.drop i))
      rw [SimpleGraph.Walk.drop_length] at a; omega
    · have b := (hmin _ hs _ h).trans (G.dist_le (p.take i))
      rw [SimpleGraph.Walk.take_length] at b; omega
  have hp := p.isPath_of_length_eq_dist (le_antisymm (hmin s hs t ht) (G.dist_le p))
  have ic : I.card=p.length-1 := by
    change ((range (p.length-1)).image (fun i ↦ p.getVert (i+1))).card=_
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj eq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have eq' : i+1=j+1 := hp.getVert_injOn (show i+1≤p.length by omega) (show j+1≤p.length by omega) eq
    omega
  have uc : U.card=A.card+B.card+I.card := by
    dsimp only [U]; rw [card_union_of_disjoint ib,card_union_of_disjoint ab]
  have count := U.card_compl_add_card
  refine ⟨ab,ib,ic,?_⟩
  change Uᶜ.card+A.card+B.card+(p.length-1)=Fintype.card V
  omega

omit [Fintype V] in
private lemma corridorInterior_neighbors [DecidableRel G.Adj] (p : G.Walk s t)
    (hp : p.length=G.dist s t) (z : V) : ((corridorInterior p).filter (G.Adj z)).card≤3 := by
  classical
  let f := fun i : Fin (p.length+1) ↦ p.getVert i
  let L := univ.filter (fun i : Fin (p.length+1) ↦ G.Adj z (p.getVert i))
  have sub : (corridorInterior p).filter (G.Adj z) ⊆ L.image f := by
    intro w hw
    obtain ⟨hwi,hzw⟩ := mem_filter.mp hw
    obtain ⟨i,_,hi,he⟩ := (mem_corridorInterior p w).mp hwi
    let j : Fin (p.length+1) := ⟨i,by omega⟩
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he ▸ hzw⟩,he.symm⟩
  exact (card_le_card sub).trans (Finset.card_image_le.trans (shortest_neighborhood_card p hp z))

/-- The actual graph-theoretic hypotheses from canonical sealing and a
shortest A-to-B corridor imply the required full degree loss budget. -/
theorem actual_corridor_degree_budget [DecidableRel G.Adj] (A B : Finset V) (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b)
    (hD : 3≤p.length) (u : ℕ)
    (hA : ∀ z∉A,(A.filter (G.Adj z)).card≤u) (hB : ∀ z∉B,(B.filter (G.Adj z)).card≤u) :
    let H := corridorSupportGraph A B p
    let r := ((A∪B)∪corridorInterior p)ᶜ.card
    (∑ x,G.degree x)≤(∑ x,H.degree x)+r*(r-1)+2*(r*(2*u+3))+4*u := by
  classical
  let I := corridorInterior p
  let U := (A∪B)∪I
  let O := Uᶜ
  let H := corridorSupportGraph A B p
  let R := corridorResidual G H
  let l := p.getVert 1
  let v := p.getVert (p.length-1)
  let T : Finset V := {l,v}
  have hp : p.length=G.dist s t := le_antisymm (hmin s hs t ht) (G.dist_le p)
  have hinj := (p.isPath_of_length_eq_dist hp).getVert_injOn
  have lne : l≠v := by
    intro eq
    have e : (1:ℕ)=p.length-1 := hinj (show 1≤p.length by omega) (show p.length-1≤p.length by omega) eq
    omega
  have lI : l∈I := (mem_corridorInterior p l).mpr ⟨1,by omega,by omega,rfl⟩
  have vI : v∈I := (mem_corridorInterior p v).mpr ⟨p.length-1,by omega,by omega,rfl⟩
  have lU : l∈U := mem_union_right _ lI
  have vU : v∈U := mem_union_right _ vI
  have htu : T⊆U := by
    intro z hz
    simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have tc : T.card=2 := by simp [T,lne]
  obtain ⟨_,hdis,_,_⟩ := actual_corridor_partition A B p hs ht hmin (by omega)
  have notA {z} (hz : z∈I) : z∉A := fun h ↦ Finset.disjoint_left.mp hdis (mem_union_left _ h) hz
  have notB {z} (hz : z∈I) : z∉B := fun h ↦ Finset.disjoint_left.mp hdis (mem_union_right _ h) hz
  have contacts {x y : V} (hx : x∈U) (hy : y∈U) (e : R.Adj x y) :
      (x∈A ∧ y=l) ∨ (x∈B ∧ y=v) ∨ (y∈A ∧ x=l) ∨ (y∈B ∧ x=v) :=
    actual_extra_contacts A B p hs ht hmin hD hx hy e
  have htip : ∀ x∈U,∀ y∈U,R.Adj x y → x∈T ∨ y∈T := by
    intro x hx y hy e
    rcases contacts hx hy e with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [T]
  have oldcap (z) (hz : z∈T) : (U.filter (R.Adj z)).card≤u := by
    simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · apply (card_le_card (t:=A.filter (G.Adj l)) _).trans (hA l (notA lI))
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨?_,e.1⟩
      rcases contacts lU hy e with h|h|h|h
      · exact False.elim (notA lI h.1)
      · exact False.elim (notB lI h.1)
      · exact h.1
      · exact False.elim (lne h.2)
    · apply (card_le_card (t:=B.filter (G.Adj v)) _).trans (hB v (notB vI))
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨?_,e.1⟩
      rcases contacts vU hy e with h|h|h|h
      · exact False.elim (notA vI h.1)
      · exact False.elim (notB vI h.1)
      · exact False.elim (lne h.2.symm)
      · exact h.1
  have outsidecap (z) (hz : z∈O) : (U.filter (R.Adj z)).card≤2*u+3 := by
    have nU : z∉U := Finset.mem_compl.mp hz
    have nA : z∉A := fun ha ↦ nU (mem_union_left _ (mem_union_left _ ha))
    have nB : z∉B := fun hb ↦ nU (mem_union_left _ (mem_union_right _ hb))
    let X := A.filter (G.Adj z)
    let Y := B.filter (G.Adj z)
    let Z := I.filter (G.Adj z)
    have sub : U.filter (R.Adj z) ⊆ (X∪Y)∪Z := by
      intro w hw
      obtain ⟨hwu,e⟩ := mem_filter.mp hw
      rcases mem_union.mp hwu with h|h
      · rcases mem_union.mp h with h|h
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,e.1⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,e.1⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨h,e.1⟩)
    have bound := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have xcap : X.card≤u := hA z nA
    have ycap : Y.card≤u := hB z nB
    have zcap : Z.card≤3 := corridorInterior_neighbors p hp z
    omega
  have budget := corridor_residual_degree_budget R O U T (by ext z;by_cases h : z∈U <;> simp [O,h])
    (Finset.disjoint_left.mpr (fun z hz h ↦ (Finset.mem_compl.mp hz) h)) htu htip (2*u+3) u outsidecap oldcap
  have degree := corridorResidual_degree G H (corridorSupportGraph_le A B p)
  change (∑ x,G.degree x)=(∑ x,H.degree x)+∑ x,R.degree x at degree
  change (∑ x,G.degree x)≤(∑ x,H.degree x)+O.card*(O.card-1)+2*(O.card*(2*u+3))+4*u
  rw [tc] at budget
  omega

/-- The remaining graph is literally the selected core, or an end has a
distinct second attachment. No isomorphism or pre-existing barbell assumed. -/
theorem actual_spanning_duplicate (A B : Finset V) (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b)
    (hD : 3≤p.length) (hall : (A∪B)∪corridorInterior p=univ)
    (hneq : G≠corridorSupportGraph A B p) :
    (∃ z∈A,z≠s ∧ G.Adj z (p.getVert 1)) ∨
    (∃ z∈B,z≠t ∧ G.Adj z (p.getVert (p.length-1))) := by
  let H := corridorSupportGraph A B p
  let R := corridorResidual G H
  have exist : ∃ x y,R.Adj x y := by
    by_contra! h
    apply hneq
    apply le_antisymm _ (corridorSupportGraph_le A B p)
    intro x y hh
    by_contra nh
    exact h x y ⟨hh,nh⟩
  obtain ⟨x,y,he⟩ := exist
  have old (z) : z∈(A∪B)∪corridorInterior p := by rw [hall]; exact mem_univ z
  have left : H.Adj s (p.getVert 1) := by
    have edge := p.adj_getVert_succ (i:=0) (by omega)
    refine ⟨by simpa using edge,Or.inr (Or.inr ⟨0,by omega,Or.inl ⟨by simp,rfl⟩⟩)⟩
  have right : H.Adj t (p.getVert (p.length-1)) := by
    have endidx : p.length-1+1=p.length := by omega
    have edge := p.adj_getVert_succ (i:=p.length-1) (by omega)
    rw [endidx,SimpleGraph.Walk.getVert_length] at edge
    refine ⟨edge.symm,Or.inr (Or.inr ⟨p.length-1,by omega,Or.inr ⟨rfl,?_⟩⟩)⟩
    rw [endidx,SimpleGraph.Walk.getVert_length]
  rcases actual_extra_contacts A B p hs ht hmin hD (old x) (old y) he with
      ⟨inA,rfl⟩|⟨inB,rfl⟩|⟨inA,rfl⟩|⟨inB,rfl⟩
  · exact Or.inl ⟨x,inA,fun eq ↦ he.2 (by simpa only [eq] using left),he.1⟩
  · exact Or.inr ⟨x,inB,fun eq ↦ he.2 (by simpa only [eq] using right),he.1⟩
  · exact Or.inl ⟨y,inA,fun eq ↦ he.2 (by simpa only [eq] using left.symm),he.1.symm⟩
  · exact Or.inr ⟨y,inB,fun eq ↦ he.2 (by simpa only [eq] using right.symm),he.1.symm⟩

#print axioms actual_extra_contacts
#print axioms actual_corridor_partition
#print axioms actual_corridor_degree_budget
#print axioms actual_spanning_duplicate
end KiwiLean.S0007

````

## KiwiLean/S0007/CorridorActualVolume.lean
SHA-256 f8c0aa88e86a9f89090ac6957d7933870a40e6309534d19c20563861e3c638cf

````lean
import KiwiLean.S0007.CorridorActualIsometry

/-! The volume in the switching certificate is the actual graph degree
volume, including the omitted vertices. The old graph on all V can be
disconnected, so we never construct a random walk on its isolated vertices. -/
namespace KiwiLean.S0007
open Finset Electrical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}

private lemma sum_on_actual_support (U : Finset V) (f : V→ℝ) (h : ∀ x∉U,f x=0) :
    ∑x,f x=∑x:U,f x := by
  classical
  let E := Equiv.sumCompl (fun x : V ↦ x∈U)
  have he := E.sum_comp f
  rw [Fintype.sum_sum_type] at he
  change (∑x:U,f x)+(∑x:{v : V//v∉U},f x)=∑x,f x at he
  have hz : (∑x:{v : V//v∉U},f x)=0 := sum_eq_zero fun x _ ↦ h x x.property
  rw [hz,add_zero] at he
  exact he.symm

omit [DecidableEq V] in
private lemma indicator_sum_eq_degree (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) :
    (∑y,if H.Adj x y then (1:ℝ) else 0)=(H.degree x:ℝ) := by
  rw [←H.card_neighborFinset_eq_degree,H.neighborFinset_eq_filter]
  simp

omit [Fintype V] in
private lemma supported_edge {A B : Finset V} (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    {x y : V} (he : (corridorSupportGraph A B p).Adj x y) :
    x∈(A∪corridorInterior p)∪B ∧ y∈(A∪corridorInterior p)∪B := by
  have pt (j) (hj : j≤p.length) : p.getVert j∈(A∪corridorInterior p)∪B := by
    by_cases h : j=0
    · subst j;rw [SimpleGraph.Walk.getVert_zero];exact mem_union_left _ (mem_union_left _ hs)
    by_cases h' : j=p.length
    · rw [h',SimpleGraph.Walk.getVert_length];exact mem_union_right _ ht
    exact mem_union_left _ (mem_union_right _ ((mem_corridorInterior p _).mpr ⟨j,by omega,by omega,rfl⟩))
  rcases he.2 with h|h|⟨j,hj,h|h⟩
  · exact ⟨mem_union_left _ (mem_union_left _ h.1),mem_union_left _ (mem_union_left _ h.2)⟩
  · exact ⟨mem_union_right _ h.1,mem_union_right _ h.2⟩
  · exact ⟨h.1.symm ▸ pt j hj.le,h.2.symm ▸ pt (j+1) (by omega)⟩
  · exact ⟨h.2.symm ▸ pt (j+1) (by omega),h.1.symm ▸ pt j hj.le⟩

/-- The nonspanning core is measured only on its connected old vertices;
its volume nevertheless equals the total degree sum counting isolated
omissions as zero. -/
theorem actual_core_degree_volume (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) :
    volume (corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m)=∑x,((corridorSupportGraph A B p).degree x:ℝ) := by
  classical
  let H := corridorSupportGraph A B p
  let U := (A∪corridorInterior p)∪B
  let J := corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m
  let R (x y : V) : ℝ := if H.Adj x y then 1 else 0
  have vanishR (x y) (hy : y∉U) : R x y=0 := ite_eq_right (fun h ↦ hy (supported_edge p hs ht h).2)
  have vanishL (x y) (hx : x∉U) : R x y=0 := ite_eq_right (fun h ↦ hx (supported_edge p hs ht h).1)
  have row (x : V) : (H.degree x:ℝ)=∑y:U,R x y :=
    (indicator_sum_eq_degree H x).symm.trans (sum_on_actual_support U (R x) (vanishR x))
  have zdeg (x) (hx : x∉U) : (H.degree x:ℝ)=0 := by
    rw [row];exact sum_eq_zero fun y _ ↦ vanishL x y hx
  obtain ⟨e,_,he,_,_⟩ := corridor_label_bijections A B p hs ht hmin m hD
  have hc (i j) : J.c i j=R (e i) (e j) := by
    change J.c i j=if H.Adj (e i) (e j) then 1 else 0
    rw [he,he];exact corridor_joined_conductance A B p hs ht hsC htC hmin m hD i j
  change (∑i,∑j,J.c i j)=∑x,(H.degree x:ℝ)
  simp_rw [hc]
  calc
    _ = ∑i,∑j:U,R (e i) j := sum_congr rfl fun i _ ↦ e.sum_comp (fun j : U ↦ R (e i) j)
    _ = ∑i:U,∑j:U,R i j := e.sum_comp (fun i : U ↦ ∑j:U,R i j)
    _ = ∑i:U,(H.degree i:ℝ) := sum_congr rfl fun i _ ↦ (row i).symm
    _ = _ := (sum_on_actual_support U (fun x ↦ (H.degree x:ℝ)) zdeg).symm

/-- The missing-degree budget in the literal electrical normalization
used by both the omitted-vertex insertion and duplicate-attachment tests. -/
theorem actual_electrical_volume_budget [DecidableRel G.Adj] (hG : G.Connected)
    (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) (hD' : 3≤p.length)
    (u : ℕ) (hA : ∀ z∉A,(A.filter (G.Adj z)).card≤u) (hB : ∀ z∉B,(B.filter (G.Adj z)).card≤u) :
    let r := ((A∪B)∪corridorInterior p)ᶜ.card
    volume (ofGraph G hG)-volume (corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m) ≤
      ((r*(r-1)+2*(r*(2*u+3))+4*u:ℕ):ℝ) := by
  let H := corridorSupportGraph A B p
  let r := ((A∪B)∪corridorInterior p)ᶜ.card
  have h := actual_corridor_degree_budget A B p hs ht hmin hD' u hA hB
  change (∑x,G.degree x)≤(∑x,H.degree x)+r*(r-1)+2*(r*(2*u+3))+4*u at h
  have hg : volume (ofGraph G hG)=∑x,(G.degree x:ℝ) :=
    sum_congr rfl fun x _ ↦ indicator_sum_eq_degree G x
  have hh := actual_core_degree_volume A B p hs ht hsC htC hmin m hD
  rw [hg,hh]
  apply sub_le_iff_le_add.mpr
  have ar : (∑x,G.degree x)≤r*(r-1)+2*(r*(2*u+3))+4*u+∑x,H.degree x := by omega
  exact_mod_cast ar

#print axioms actual_core_degree_volume
#print axioms actual_electrical_volume_budget
end KiwiLean.S0007

````

## KiwiLean/S0007/CorridorCertificate.lean
SHA-256 d449a9c09903b93267a6e0603d8f9fb54d511f4625595c2295cd7ed13a60ec74

````lean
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

````

## KiwiLean/S0007/CorridorClique.lean
SHA-256 19274b97f8639dec4fb12d90f061fddc30e31b85e5426c37ceab85e5db0764e6

````lean
import KiwiLean.S0007.LayerBridges
import KiwiLean.S0007.ShortEdges
import KiwiLean.S0007.NetworkBounds
import KiwiLean.S0007.ShapeComparisons

/-! No potential or resistance hypotheses are needed to force short-edge
completion at the ends of a stable shortest corridor. The only quantitative
criterion compares a vertex counting statistic, the actual cut mass and K.
-/
namespace KiwiLean.S0007.Electrical
noncomputable section
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma resistance_triangle (N : Network V) (x y z : V) :
    resistance N x z ≤ resistance N x y+resistance N y z := by
  have h₁ := (abs_le.mp (abs_transfer_le N x y x z)).2
  have h₂ := (abs_le.mp (abs_transfer_le N y z x z)).2
  rw [← reciprocity N x z x y] at h₁
  rw [← reciprocity N x z y z] at h₂
  rw [voltage_ground] at h₂
  change voltage N x z x≤_
  linarith only [h₁,h₂]

private lemma partial_fromPoint (N : Network V) (B : Finset V) {b : ℝ} (z : V)
    (hb : ∀ t∈B,b≤resistance N z t) :
    b*massOn (degreeMass N) B ≤ fromPoint (degreeMass N) (resistance N) z := by
  unfold massOn weightMass fromPoint
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : t∈B
  · simp only [onSet,ite_eq_left ht]
    simpa only [mul_comm b] using mul_le_mul_of_nonneg_left (hb t ht) (degreeMass_nonneg N t)
  · simp [onSet,ht,mul_nonneg (degreeMass_nonneg N t) (resistance_nonneg N z t)]

/-- A shortest corridor with r outsiders forces every vertex within distance
d of its first cluster to have the displayed full resistance-weighted
moment. This is the strict switching gain used to complete its near-clique. -/
theorem point_moment_of_corridor (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (A B E : Finset V) {a b s z : V} (w : G.Walk a b)
    (ha : a∈A) (hb : b∈B) (hs : s∈A)
    (hmin : ∀ i∈A, ∀ j∈B,w.length≤G.dist i j)
    (hcover : ∀ v, v∈A ∨ v∈B ∨ v∈E ∨ ∃ i≤w.length,v=w.getVert i) :
    (((w.length-2-2*E.card:ℕ):ℝ)-G.dist s z)*massOn (degreeMass (ofGraph G hG)) B ≤
      fromPoint (degreeMass (ofGraph G hG)) (resistance (ofGraph G hG)) z := by
  apply partial_fromPoint
  intro t ht
  have h := resistance_of_shortest_cluster_corridor G hG A B E a b s t w ha hb hs ht hmin hcover
  have tri := resistance_triangle (ofGraph G hG) s z t
  have d := resistance_le_graph_distance G hG s z
  linarith only [tri,h,d]

/-- At a graph maximal even only with respect to single edge insertions,
a pair near the same corridor end whose common-neighbor count clears the
displayed threshold is adjacent. -/
theorem force_corridor_edge [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (A B E C : Finset V) {a b s t x y : V} (w : G.Walk a b)
    (ha : a∈A) (hb : b∈B) (hs : s∈A) (ht : t∈A)
    (hmin : ∀ i∈A, ∀ j∈B,w.length≤G.dist i j)
    (hcover : ∀ v, v∈A ∨ v∈B ∨ v∈E ∨ ∃ i≤w.length,v=w.getVert i)
    (i : V) (hmax : randomTarget (ofGraph (G ⊔ SimpleGraph.edge x y)
      (hG.mono le_sup_left)) i≤randomTarget (ofGraph G hG) i)
    (hxy : x≠y) (hne : C.Nonempty) (hx : ∀ j∈C,G.Adj x j) (hy : ∀ j∈C,G.Adj y j)
    (hnum : let N := ofGraph G hG
      let g : ℝ := ((w.length-2-2*E.card:ℕ):ℝ)
      2*(volume N+2)^2 < (C.card:ℝ)^2*
        ((2*g-G.dist s x-G.dist t y)*massOn (degreeMass N) B-2*randomTarget N i)) :
    G.Adj x y := by
  by_contra hn
  apply (not_lt_of_ge hmax)
  apply profitable_common_neighbors G hG x y hxy hn C hne hx hy i
  have px := point_moment_of_corridor G hG A B E (z:=x) w ha hb hs hmin hcover
  have py := point_moment_of_corridor G hG A B E (z:=y) w ha hb ht hmin hcover
  have hr := resistance_nonneg (ofGraph G hG) x y
  apply lt_of_lt_of_le hnum
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [px,py,hr]

#print axioms force_corridor_edge
end
end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/CorridorDegreeBudget.lean
SHA-256 b06069c91202c1c116db5cca0e9ba00345099ed6f8ca6a77efb7cf686ad6529c

````lean
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Count residual *directed* incidences. This avoids any dependence on
unordered-edge multiplicities when transporting the true degree volumes.
The inputs count neighbors into the actual support and classify the contacts
at the two corridor tips; neither probability nor asymptotic arithmetic is
an assumption of the combinatorial lemma. -/
namespace KiwiLean.S0007
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The extra edges, on the full vertex type including omitted vertices. -/
def corridorResidual (G H : SimpleGraph V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ ¬H.Adj i j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,fun h' ↦ h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

instance corridorResidualDec (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (corridorResidual G H).Adj := fun i j ↦
  inferInstanceAs (Decidable (G.Adj i j ∧ ¬H.Adj i j))

private def orderedInc (R : SimpleGraph V) [DecidableRel R.Adj] (S T : Finset V) : ℕ :=
  ∑ x∈S,∑ y∈T,if R.Adj x y then 1 else 0

omit [DecidableEq V] in
private lemma degree_indicator (R : SimpleGraph V) [DecidableRel R.Adj] (x : V) :
    R.degree x=∑ y,if R.Adj x y then 1 else 0 := by
  rw [←R.card_neighborFinset_eq_degree,R.neighborFinset_eq_filter,Finset.card_filter]

omit [DecidableEq V] in
/-- The change of total degree is the *full* directed residual degree sum. -/
theorem corridorResidual_degree (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : H≤G) : (∑ x,G.degree x)=(∑ x,H.degree x)+∑ x,(corridorResidual G H).degree x := by
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [degree_indicator,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  change (if G.Adj x y then 1 else 0) =
    (if H.Adj x y then 1 else 0)+(if G.Adj x y ∧ ¬H.Adj x y then 1 else 0)
  by_cases hh : H.Adj x y
  · simp [hh,hle hh]
  · simp [hh]

omit [Fintype V] [DecidableEq V] in
private lemma orderedInc_symm (R : SimpleGraph V) [DecidableRel R.Adj] (S T : Finset V) :
    orderedInc R S T=orderedInc R T S := by
  unfold orderedInc
  rw [Finset.sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by simp only [R.adj_comm x y]

omit [Fintype V] in
private lemma orderedInc_union (R : SimpleGraph V) [DecidableRel R.Adj] {S T : Finset V}
    (h : Disjoint S T) (U : Finset V) : orderedInc R (S∪T) U=orderedInc R S U+orderedInc R T U :=
  Finset.sum_union h

omit [Fintype V] [DecidableEq V] in
private lemma orderedInc_bound (R : SimpleGraph V) [DecidableRel R.Adj] (S T : Finset V)
    {b : ℕ} (h : ∀ x∈S,(T.filter (R.Adj x)).card≤b) : orderedInc R S T≤S.card*b := by
  calc
    _ ≤ ∑ _x∈S,b := Finset.sum_le_sum (fun x hx ↦ by simpa only [Finset.card_filter] using h x hx)
    _ = _ := by simp

omit [Fintype V] in
/-- Old-old extra edges are covered by the terminal path vertices; this
bounds both orientations, including when both endpoints are terminals. -/
private lemma orderedInc_old (R : SimpleGraph V) [DecidableRel R.Adj] (U T : Finset V)
    (htu : T⊆U) (hcover : ∀ x∈U,∀ y∈U,R.Adj x y → x∈T ∨ y∈T) :
    orderedInc R U U≤2*orderedInc R T U := by
  let W := U \ T
  have hw : W∪T=U := Finset.sdiff_union_of_subset htu
  have hd : Disjoint W T := Finset.sdiff_disjoint
  have row (S) : orderedInc R U S=orderedInc R W S+orderedInc R T S := by
    calc
      _ = orderedInc R (W∪T) S := by rw [hw]
      _ = _ := orderedInc_union R hd S
  have col (S) : orderedInc R S U=orderedInc R S W+orderedInc R S T :=
    (orderedInc_symm R S U).trans ((row S).trans
      (congrArg₂ Nat.add (orderedInc_symm R W S) (orderedInc_symm R T S)))
  have empty : orderedInc R W W=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    obtain ⟨hxU,hxN⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyU,hyN⟩ := Finset.mem_sdiff.mp hy
    exact ite_eq_right (fun h ↦ (hcover x hxU y hyU h).elim hxN hyN)
  have h₁ := row U
  have h₂ := col W
  have h₃ := col T
  have h₄ := orderedInc_symm R W T
  omega

/-- Degree-budget interface for the actual omitted-vertex set O, its
complement U, and a terminal cover T of the old-old residual edges.
No division by |O|: this remains informative at |O|=0 and |O|=1. -/
theorem corridor_residual_degree_budget (R : SimpleGraph V) [DecidableRel R.Adj]
    (O U T : Finset V) (hpart : O∪U=univ) (hdis : Disjoint O U) (htu : T⊆U)
    (hcover : ∀ x∈U,∀ y∈U,R.Adj x y → x∈T ∨ y∈T)
    (b c : ℕ) (hO : ∀ z∈O,(U.filter (R.Adj z)).card≤b)
    (hT : ∀ z∈T,(U.filter (R.Adj z)).card≤c) :
    (∑ x,R.degree x)≤O.card*(O.card-1)+2*(O.card*b)+2*(T.card*c) := by
  have row (S) : orderedInc R univ S=orderedInc R O S+orderedInc R U S := by
    calc
      _ = orderedInc R (O∪U) S := by rw [hpart]
      _ = _ := orderedInc_union R hdis S
  have col (S) : orderedInc R S univ=orderedInc R S O+orderedInc R S U :=
    (orderedInc_symm R S univ).trans ((row S).trans
      (congrArg₂ Nat.add (orderedInc_symm R O S) (orderedInc_symm R U S)))
  have self : orderedInc R O O≤O.card*(O.card-1) := by
    apply orderedInc_bound
    intro z hz
    rw [← Finset.card_erase_of_mem hz]
    apply card_le_card
    intro w hw
    obtain ⟨hw,hzw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨hzw.ne.symm,hw⟩
  have deg : (∑x,R.degree x)=orderedInc R univ univ := by simp only [orderedInc,degree_indicator]
  have a₁ := row univ
  have a₂ := col O
  have a₃ := col U
  have a₄ := orderedInc_symm R O U
  have co := orderedInc_bound R O U hO
  have ct := orderedInc_bound R T U hT
  have oo := orderedInc_old R U T htu hcover
  omega

#print axioms corridorResidual_degree
#print axioms corridor_residual_degree_budget
end KiwiLean.S0007

````

## KiwiLean/S0007/CorridorDuplicateSwitch.lean
SHA-256 ddf187bff6095d3b90d164207d5092e26b83050a9301341055fc396e102fdb0b

````lean
import KiwiLean.S0007.CorridorMaximizerSwitch

/-! No second attachment survives the same-vertex maximizing property:
the selected bare core can itself replace the graph. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} {s t : V}

omit [Nontrivial V] in
lemma add_unit_dominated_actual_pair (J N : Network V) (x y : V) (hxy : x≠y)
    (hbase : ∀ i j,J.c i j≤N.c i j) (hmiss : J.c x y=0) (hbond : N.c x y=1) :
    ∀ i j,(addUnit J x y).c i j≤N.c i j := by
  intro i j
  have hjyx := (J.symm y x).trans hmiss
  have hnyx := (N.symm y x).trans hbond
  change J.c i j+KiwiLean.S0001.Cut.cutDelta x i*KiwiLean.S0001.Cut.cutDelta y j+
    KiwiLean.S0001.Cut.cutDelta y i*KiwiLean.S0001.Cut.cutDelta x j≤N.c i j
  by_cases ix : i=x <;> by_cases iy : i=y <;> by_cases jx : j=x <;> by_cases jy : j=y <;>
    simp_all [KiwiLean.S0001.Cut.cutDelta]

omit [Fintype V] [Nontrivial V] in
lemma corridor_interior_reverse (p : G.Walk s t) : corridorInterior p.reverse=corridorInterior p := by
  ext x
  rw [mem_corridorInterior,mem_corridorInterior]
  simp only [SimpleGraph.Walk.length_reverse,SimpleGraph.Walk.getVert_reverse]
  constructor
  · rintro ⟨i,hi,hj,he⟩
    exact ⟨p.length-i,by omega,by omega,he⟩
  · rintro ⟨i,hi,hj,he⟩
    exact ⟨p.length-i,by omega,by omega,by rwa [show p.length-(p.length-i)=i by omega]⟩

omit [Fintype V] [Nontrivial V] in
lemma corridor_split_simple (A B : Finset V) (a : A) (b : B) (m : ℕ) :
    SimpleUnit (corridorSplit A B a b m) := by
  let : Nonempty A := ⟨a⟩
  let : Nonempty B := ⟨b⟩
  exact simpleUnit_join _ _ _ _ (simpleUnit_ofGraph (⊤ : SimpleGraph A) SimpleGraph.connected_top)
    (simpleUnit_join _ _ _ _ (simpleUnit_ofGraph _ (SimpleGraph.connected_pathGraph_add_one m))
      (simpleUnit_ofGraph (⊤ : SimpleGraph B) SimpleGraph.connected_top))

/-- The selected support spans, but may have more edges in G. A second
attachment at the first interior vertex alone violates same-type maximality. -/
theorem actual_maximizer_no_left_duplicate [DecidableRel G.Adj] (hG : G.Connected) (x : V)
    (hm : IsGlobalKemenyMaximizer G hG x)
    (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hAC : G.IsClique (A : Set V)) (hBC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (hU : (A∪corridorInterior p)∪B=univ) (hb : DuplicateMargin hG A B ⟨s,hs⟩ ⟨t,ht⟩ m)
    (z : A) (hz : z.val≠s) : ¬G.Adj z (p.getVert 1) := by
  classical
  intro hzedge
  let a : A := ⟨s,hs⟩
  let b : B := ⟨t,ht⟩
  let W := Fin (m+1)⊕B
  let U := (A∪corridorInterior p)∪B
  let H := corridorSupportGraph A B p
  let J := corridorSplit A B a b m
  let q : W := .inl 0
  let v : A⊕W := .inl z
  let w : A⊕W := .inr q
  obtain ⟨old,_,hold,_,_⟩ := corridor_label_bijections A B p hs ht hmin m hD
  have sur : Function.Surjective (Subtype.val : U→V) := by
    intro i
    exact ⟨⟨i,by change i∈(A∪corridorInterior p)∪B;rw [hU];exact mem_univ _⟩,rfl⟩
  let f := (Equiv.sumAssoc A (Fin (m+1)) B).symm
  let e := (f.trans old).trans (Equiv.ofBijective (Subtype.val : U→V) ⟨Subtype.val_injective,sur⟩)
  have points (i) : e i=corridorLabel A B p m (f i) := hold (f i)
  let N := G.comap e
  let dN : DecidableRel N.Adj := Classical.decRel _
  let : DecidableRel N.Adj := dN
  let iso : N≃g G := SimpleGraph.Iso.comap e G
  have hg := iso.connected_iff.mpr hG
  let : Nontrivial (A⊕W) := e.nontrivial
  have hi (i j) : J.c i j≤(ofGraph N hg).c i j := by
    have hc := (first_bridge_rebracket _ _ _ _ _ _ _ i j).trans
      (corridor_joined_conductance A B p hs ht hAC hBC hmin m hD (f i) (f j))
    change J.c i j=if H.Adj (corridorLabel A B p m (f i)) (corridorLabel A B p m (f j)) then 1 else 0 at hc
    rw [←points,←points] at hc
    rw [hc]
    change (if H.Adj (e i) (e j) then (1:ℝ) else 0)≤(if N.Adj i j then 1 else 0)
    by_cases h : H.Adj (e i) (e j)
    · have h' : N.Adj i j := (corridorSupportGraph_le A B p) h
      simp [h,h']
    · simp only [ite_eq_right h];split <;> norm_num
  have za : z≠a := fun eq ↦ hz (congrArg Subtype.val eq)
  have zunit : 1≤(occupiedClique A a).c z a := by
    change 1≤(if z≠a then (1:ℝ) else 0);simp [za]
  have miss : J.c v w=0 := by
    change (if z=a ∧ q=q then (1:ℝ) else 0)=0
    simp [za]
  have ev : e v=z.val := points v
  have ew : e w=p.getVert 1 := points w
  have edge : N.Adj v w := by change G.Adj (e v) (e w);rwa [ev,ew]
  have bond : (ofGraph N hg).c v w=1 := by change (if N.Adj v w then (1:ℝ) else 0)=1;simp [edge]
  have hbound := add_unit_dominated_actual_pair J (ofGraph N hg) v w (by simp [v,w]) hi miss bond
  have vol := electrical_volume_graphIso N G hg hG iso
  have cc : (Fintype.card (A⊕W):ℝ)=(Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_congr e
  have win := spanning_second_attachment_not_max (occupiedClique A a) (corridorRight B b m)
    a q z za zunit N hg hbound (by dsimp only; rw [cc,vol]; exact hb) (e.symm x)
  obtain ⟨T,dT,hT,eqT⟩ := simpleUnit_realization J (corridor_split_simple A B a b m)
  let : DecidableRel T.Adj := dT
  have upper := same_type_maximizer_bounds_equiv hG x hm T hT e.symm (e.symm x)
  rw [eqT] at upper
  have equality := randomTarget_graphIso N G hg hG iso (e.symm x) x
  exact (not_lt_of_ge upper) (equality ▸ win)

/-- Both attachment orientations are covered, using the literal reverse
walk in the right-hand case. No spanning graph edges other than the two
cliques and the chosen consecutive path edges remain. -/
theorem actual_maximizer_no_extra_attachment [DecidableRel G.Adj] (hG : G.Connected) (x : V)
    (hm : IsGlobalKemenyMaximizer G hG x)
    (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hAC : G.IsClique (A : Set V)) (hBC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) (hD' : 3≤p.length)
    (hU : (A∪corridorInterior p)∪B=univ)
    (hb : DuplicateMargin hG A B ⟨s,hs⟩ ⟨t,ht⟩ m)
    (hb' : DuplicateMargin hG B A ⟨t,ht⟩ ⟨s,hs⟩ m) : G=corridorSupportGraph A B p := by
  by_contra h
  have hall : (A∪B)∪corridorInterior p=univ := by simpa only [Finset.union_right_comm] using hU
  rcases actual_spanning_duplicate A B p hs ht hmin hD' hall h with ⟨z,hz,hne,he⟩|⟨z,hz,hne,he⟩
  · exact actual_maximizer_no_left_duplicate hG x hm A B p hs ht hAC hBC hmin m hD hU hb ⟨z,hz⟩ hne he
  · have hmin' (b) (h : b∈B) (a) (h' : a∈A) : p.reverse.length≤G.dist b a := by
      rw [SimpleGraph.Walk.length_reverse,SimpleGraph.dist_comm]; exact hmin a h' b h
    have hU' : (B∪corridorInterior p.reverse)∪A=univ := by
      simpa only [corridor_interior_reverse,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm] using hU
    exact actual_maximizer_no_left_duplicate hG x hm B A p.reverse ht hs hBC hAC hmin' m
      (by simpa only [SimpleGraph.Walk.length_reverse] using hD) hU' hb' ⟨z,hz⟩ hne
      (by simpa only [SimpleGraph.Walk.getVert_reverse] using he)

#print axioms add_unit_dominated_actual_pair
#print axioms actual_maximizer_no_left_duplicate
#print axioms actual_maximizer_no_extra_attachment
end
end KiwiLean.S0007

````

## KiwiLean/S0007/CorridorGeodesics.lean
SHA-256 c3070c61834aa18875e3db32d36e2335312efe6b0016d398284d409b876e94cf

````lean
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Fin

/-! Detours and the three-position neighborhood bound for an actual shortest
walk, independent of heavy clusters or electrical-network constructions. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
section Geodesic
variable {V : Type*} {G : SimpleGraph V} {s t : V}

theorem shortest_detour (p : G.Walk s t) (hp : p.length=G.dist s t)
    (i j : ℕ) (hj : j≤p.length) (q : G.Walk (p.getVert i) (p.getVert j)) :
    j ≤ i + q.length := by
  have h := G.dist_le (((p.take i).append q).append (p.drop j))
  rw [← hp] at h
  simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.take_length,
    SimpleGraph.Walk.drop_length] at h
  omega

theorem shortest_no_chord (p : G.Walk s t) (hp : p.length=G.dist s t)
    (i j : ℕ) (hj : j≤p.length) (h : G.Adj (p.getVert i) (p.getVert j)) :
    j ≤ i + 1 := by
  simpa using shortest_detour p hp i j hj (.cons h .nil)

theorem shortest_neighborhood_width (p : G.Walk s t) (hp : p.length=G.dist s t)
    (z : V) (i j : ℕ) (hj : j≤p.length) (hi' : G.Adj z (p.getVert i))
    (hj' : G.Adj z (p.getVert j)) : j ≤ i + 2 := by
  simpa using shortest_detour p hp i j hj (.cons hi'.symm (.cons hj' .nil))

theorem shortest_neighborhood_card [DecidableRel G.Adj] (p : G.Walk s t)
    (hp : p.length=G.dist s t) (z : V) :
    (univ.filter fun i : Fin (p.length+1) ↦ G.Adj z (p.getVert i)).card≤3 := by
  classical
  let S := univ.filter fun i : Fin (p.length+1) ↦ G.Adj z (p.getVert i)
  change S.card≤3
  by_cases hn : S.Nonempty
  · let k := S.min' hn
    have hk : k ∈ S := S.min'_mem hn
    have hbound (i : S) : k.val ≤ i.val.val ∧ i.val.val ≤ k.val+2 := by
      refine ⟨Finset.min'_le _ _ i.property,?_⟩
      exact shortest_neighborhood_width p hp z k.val i.val.val (by have := i.val.isLt; omega)
        (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp i.property).2
    let f : S → Fin 3 := fun i ↦ ⟨i.val.val-k.val,by have := hbound i; omega⟩
    have hf : Function.Injective f := by
      intro i j h
      have hh := congrArg Fin.val h
      change i.val.val-k.val = j.val.val-k.val at hh
      apply Subtype.ext; apply Fin.ext
      have := hbound i; have := hbound j
      omega
    simpa using Fintype.card_le_of_injective f hf
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

end Geodesic
#print axioms shortest_neighborhood_card
end
end KiwiLean.S0007

````

## KiwiLean/S0007/CorridorGeometry.lean
SHA-256 3464cdfaca6c52c7d9fcdc09d4313ded2166f2283d2c382158eefcb4ede1c6bf

````lean
import KiwiLean.S0007.CorridorGeodesics

/-! The elementary geometry behind the exceptional-edge budget in §3:
a shortest corridor has no chords, a vertex sees at most three of its
positions, and the two terminal clusters can only attach at the first
and last steps. Each conclusion is proved from actual graph geodesicity. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {V : Type*} {G : SimpleGraph V} {s t : V}

theorem cluster_corridor_attachments (A B : Set V) (p : G.Walk s t) (hs : s ∈ A)
    (ht : t ∈ B) (hshort : ∀ a ∈ A, ∀ b ∈ B, ∀ q : G.Walk a b, p.length ≤ q.length)
    (i : ℕ) (hi : i≤p.length) :
    (∀ a∈A, G.Adj a (p.getVert i) → i≤1) ∧
    (∀ b∈B, G.Adj b (p.getVert i) → p.length ≤ i+1) := by
  constructor
  · intro a ha he
    have h := hshort a ha t ht (.cons he (p.drop i))
    simp only [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.drop_length] at h
    omega
  · intro b hb he
    have h := hshort s hs b hb ((p.take i).concat he.symm)
    simp only [SimpleGraph.Walk.length_concat,SimpleGraph.Walk.take_length] at h
    omega

#print axioms shortest_neighborhood_card
#print axioms cluster_corridor_attachments
end
end KiwiLean.S0007

````

## KiwiLean/S0007/CorridorMarginArithmetic.lean
SHA-256 21ae463b2e0c8388da7b04263715d36bf1c4a980ebc7f53513cf949b5389f70d

````lean
import KiwiLean.S0007.CorridorDuplicateSwitch

/-! Finite last-switch inequalities. A coarse 1/20 side mass already
suffices at the manuscript's threshold, with room for rounding in the
common-neighbor cap. -/
namespace KiwiLean.S0007
theorem corridor_margin_arithmetic (n t r u M J K P Q : ℝ)
    (hn : 10^40≤n) (ht : 0≤t) (htn : t^2=n)
    (hr : 0≤r) (hrs : r≤4260*t) (hrn : r≤n) (hu : u≤3*t)
    (hm : 0<M) (hm' : M≤n^2) (hj : 0≤J) (hj' : J≤n^2)
    (hk : 2*K≤n^3) (hp : n^2/20≤P) (hq : n^2/20≤Q)
    (hdeg : M-J≤r^2+2*r*(2*u+3)+4*u) :
    (1≤r → n*(M-J)*(J+2*r)<r*(P*Q-2*K)) ∧
    (r=0 → n*(M-J)<((1/3:ℝ)*P*Q)/M) := by
  have npos : 0<n := by linarith
  have tlarge : 10^9≤t := by
    by_contra! h
    have H := mul_nonneg (sub_nonneg.mpr h.le) (show 0≤10^9+t by positivity)
    nlinarith only [H,htn,hn]
  have np : 0≤n^2/20 := by positivity
  have prod := mul_le_mul hp hq np (np.trans hp)
  have hprod : n^4/400≤P*Q := by nlinarith only [prod]
  have n3 : n^3≤n^4/800 := by
    nlinarith only [mul_nonneg (pow_nonneg npos.le 3) (show 0≤n-800 by linarith)]
  have left : n^4/800≤P*Q-2*K := by linarith only [hprod,n3,hk]
  have num : 12900*t<n/800 := by
    have H := mul_pos (show 0<t by linarith) (show 0<t-10320000 by linarith)
    nlinarith only [H,htn]
  have rN : J+2*r≤3*n^2 := by
    nlinarith only [hj',hrn,mul_nonneg npos.le (show 0≤n-1 by linarith)]
  constructor
  · intro rpos
    have d : M-J≤4300*r*t := by
      have A := mul_le_mul_of_nonneg_left hrs hr
      have B := mul_le_mul_of_nonneg_left hu hr
      have C := mul_nonneg (sub_nonneg.mpr rpos) ht
      have D := mul_nonneg hr (show 0≤t-1 by linarith)
      nlinarith only [A,B,C,D,hdeg,hu]
    have bound : n*(M-J)*(J+2*r)≤12900*r*t*n^3 := by
      have one := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d npos.le)
        (show 0≤J+2*r by positivity)
      have two := mul_le_mul_of_nonneg_left rN (show 0≤n*(4300*r*t) by positivity)
      nlinarith only [one,two]
    have less := mul_lt_mul_of_pos_left num (mul_pos (show 0<r by linarith) (pow_pos npos 3))
    exact bound.trans_lt (lt_of_lt_of_le (by nlinarith only [less] : 12900*r*t*n^3<r*(n^4/800))
      (mul_le_mul_of_nonneg_left left hr))
  · rintro rfl
    have d : M-J≤12*t := by nlinarith only [hdeg,hu]
    apply (lt_div_iff₀ hm).mpr
    have one := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d npos.le) hm.le
    have two := mul_le_mul_of_nonneg_left hm' (show 0≤n*(12*t) by positivity)
    have num' : 12*t<n/1200 := by linarith
    have less := mul_lt_mul_of_pos_left num' (pow_pos npos 3)
    nlinarith only [one,two,less,hprod]

#print axioms corridor_margin_arithmetic
end KiwiLean.S0007

````

## KiwiLean/S0007/CorridorMaximizerSwitch.lean
SHA-256 0e59c452f104a3348be69c9773aad772631870169e66f41f92c7a589592ff827

````lean
import KiwiLean.S0007.CorridorActualVolume
import KiwiLean.S0007.CorridorCertificate
import KiwiLean.S0007.MaximizerBestCut

/-! The two electrical switches on the *original* fixed vertex set. The
first edge of the shortest clique-to-clique corridor is the cut, not an
extra edge joining two artificially isolated cliques. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} {s t : V}

abbrev corridorRight (B : Finset V) (b : B) (m : ℕ) :=
  unitJoin (corridorMiddle m) (occupiedClique B b) (Fin.last m) b
abbrev corridorSplit (A B : Finset V) (a : A) (b : B) (m : ℕ) :=
  unitJoin (occupiedClique A a) (corridorRight B b m) a (.inl 0)

def InsertionMargin [DecidableRel G.Adj] (hG : G.Connected)
    (A B : Finset V) (a : A) (b : B) (m k : ℕ) : Prop :=
  let J := corridorSplit A B a b m
  let L := leftVertices A (Fin (m+1)⊕B)
  let r := (k:ℝ)
  r*(massOn (degreeMass J) L*massOn (degreeMass J) Lᶜ-2*randomTarget J (.inl a)) >
    (Fintype.card V:ℝ)*(volume (ofGraph G hG)-volume J)*(volume J+2*r)
def DuplicateMargin [DecidableRel G.Adj] (hG : G.Connected)
    (A B : Finset V) (a : A) (b : B) (m : ℕ) : Prop :=
  let J := corridorSplit A B a b m
  let L := leftVertices A (Fin (m+1)⊕B)
  (Fintype.card V:ℝ)*(volume (ofGraph G hG)-volume J) <
    ((1/3:ℝ)*massOn (degreeMass J) L*massOn (degreeMass J) Lᶜ)/volume (ofGraph G hG)

section Transport
variable {W : Type*} [Fintype W] [DecidableEq W]
omit [Nontrivial V] in
lemma electrical_volume_equiv_conductance (A : Network V) (B : Network W) (e : V≃W)
    (h : ∀ i j,A.c i j=B.c (e i) (e j)) : volume A=volume B := by
  change (∑i,∑j,A.c i j)=∑i,∑j,B.c i j
  simp_rw [h]
  calc
    _ = ∑i,∑j,B.c (e i) j := Finset.sum_congr rfl fun i _ ↦ e.sum_comp (B.c (e i))
    _ = _ := e.sum_comp (fun i ↦ ∑j,B.c i j)

omit [Nontrivial V] in
lemma electrical_volume_graphIso (G : SimpleGraph V) (T : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hG : G.Connected) (hT : T.Connected)
    (e : G≃g T) : volume (ofGraph G hG)=volume (ofGraph T hT) := by
  apply electrical_volume_equiv_conductance _ _ e.toEquiv
  intro i j
  change (if G.Adj i j then (1:ℝ) else 0)=(if T.Adj (e i) (e j) then 1 else 0)
  simp only [e.map_adj_iff]

/-- Pull a competitor back to the fixed type, preserving its actual
transition network and K. The global maximum is never applied to a graph
on any other vertex set. -/
theorem same_type_maximizer_bounds_equiv [DecidableRel G.Adj] (hG : G.Connected) (x : V)
    (hm : IsGlobalKemenyMaximizer G hG x)
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.Connected) (e : V≃W) (y : W) :
    randomTarget (ofGraph H hH) y≤randomTarget (ofGraph G hG) x := by
  classical
  let : Nontrivial W := e.symm.nontrivial
  let T := H.comap e
  let dT : DecidableRel T.Adj := Classical.decRel _
  let : DecidableRel T.Adj := dT
  let eg : T≃g H := SimpleGraph.Iso.comap e H
  have ht := eg.connected_iff.mpr hH
  exact (randomTarget_graphIso T H ht hH eg x y).symm.trans_le (hm T dT ht)
end Transport

omit [Fintype V] [Nontrivial V] in
private lemma occupied_simple (A : Finset V) (a : A) : SimpleUnit (occupiedClique A a) := by
  let : Nonempty A := ⟨a⟩
  exact simpleUnit_ofGraph (⊤ : SimpleGraph A) SimpleGraph.connected_top

omit [Fintype V] [Nontrivial V] in
private lemma corridor_right_simple (B : Finset V) (b : B) (m : ℕ) :
    SimpleUnit (corridorRight B b m) :=
  simpleUnit_join _ _ _ _ (simpleUnit_ofGraph _ _) (occupied_simple B b)

/-- A positive number of genuine omitted vertices and the scalar insertion
margin contradict maximality among all connected graphs on V itself. -/
theorem actual_maximizer_no_omissions [DecidableRel G.Adj] (hG : G.Connected) (x : V)
    (hm : IsGlobalKemenyMaximizer G hG x)
    (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hAC : G.IsClique (A : Set V)) (hBC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (hb : let k:=((A∪corridorInterior p)∪B)ᶜ.card
      0<k → InsertionMargin hG A B ⟨s,hs⟩ ⟨t,ht⟩ m k) :
    (A∪corridorInterior p)∪B=univ := by
  classical
  let U := (A∪corridorInterior p)∪B
  have enough : Uᶜ.card=0 → U=univ := fun h ↦
    (Finset.compl_eq_empty_iff U).mp (Finset.card_eq_zero.mp h)
  apply enough
  cases hk : Uᶜ.card with
  | zero => rfl
  | succ k =>
    exfalso
    obtain ⟨e,_,hinc⟩ := actual_first_edge_finite_omissions A B p hs ht hAC hBC hmin m k hD hk
    let a : A := ⟨s,hs⟩
    let b : B := ⟨t,ht⟩
    let W := Fin (m+1)⊕B
    let J := corridorSplit A B a b m
    let N := G.comap e
    let iso : N≃g G := SimpleGraph.Iso.comap e G
    have hg := iso.connected_iff.mpr hG
    let : Nontrivial ((A⊕W)⊕Fin (k+1)) := e.nontrivial
    have vol := electrical_volume_graphIso N G hg hG iso
    have cc : (Fintype.card ((A⊕W)⊕Fin (k+1)):ℝ)=(Fintype.card V:ℝ) := by
      exact_mod_cast Fintype.card_congr e
    have margin := hb (by change 0<Uᶜ.card; omega)
    change InsertionMargin hG A B a b m Uᶜ.card at margin
    rw [hk] at margin
    unfold InsertionMargin at margin
    simp only [Nat.cast_succ] at margin
    have win := exists_winning_simple_corridor (occupiedClique A a) (corridorRight B b m)
      a (.inl 0) k (occupied_simple A a) (corridor_right_simple B b m) N hg hinc
      (.inl a) (e.symm x) (by dsimp only; rw [cc,vol]; exact margin)
    obtain ⟨card,H,dH,hH,win⟩ := win
    let : DecidableRel H.Adj := dH
    let f := e.symm.trans (Fintype.equivOfCardEq card)
    have upper := same_type_maximizer_bounds_equiv hG x hm H hH f (f x)
    have equality := randomTarget_graphIso N G hg hG iso (e.symm x) x
    exact (not_lt_of_ge upper) (equality ▸ win (f x))

#print axioms electrical_volume_equiv_conductance
#print axioms same_type_maximizer_bounds_equiv
#print axioms actual_maximizer_no_omissions
end
end KiwiLean.S0007

````

## KiwiLean/S0007/CorridorRelabel.lean
SHA-256 b8645bdd8906aad8ac7eca30c31e141b5738cbce5f9586318cc3df5b14a17384

````lean
import KiwiLean.S0007.NetworkBounds

/-! True same-order comparisons: network equivalences, not bare card
identities, preserve the actual simple-random-walk random-target value. -/
namespace KiwiLean.S0007.Electrical
open Finset
variable {V W : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  [Fintype W] [DecidableEq W] [Nontrivial W]

/-- Isometric conductance data give the same Kemeny value at arbitrary
starting vertices. No additional uniqueness result for Poisson solutions
is needed: two embedded Rayleigh comparisons transport every resistance. -/
theorem randomTarget_equiv_conductance (A : Network V) (B : Network W) (e : V ≃ W)
    (hc : ∀ i j,A.c i j=B.c (e i) (e j)) (x : V) (y : W) :
    randomTarget A x=randomTarget B y := by
  have hd (i : V) : degreeMass A i=degreeMass B (e i) := by
    change (∑j,A.c i j)=∑j,B.c (e i) j
    simp_rw [hc]
    exact e.sum_comp (B.c (e i))
  have hback (i j : W) : B.c i j≤A.c (e.symm i) (e.symm j) := by rw [hc]; simp
  have hr (i j : V) : resistance A i j=resistance B (e i) (e j) := by
    apply le_antisymm
    · simpa only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using
        rayleigh_embedded B A e.symm.toEmbedding hback (e i) (e j)
    · exact rayleigh_embedded A B e.toEmbedding (fun i j ↦ (hc i j).le) i j
  have hm : weightMass (degreeMass A)=weightMass (degreeMass B) := by
    unfold weightMass
    simp_rw [hd]
    exact e.sum_comp (degreeMass B)
  let w := fun i j : W ↦ degreeMass B i*degreeMass B j*resistance B i j
  have hs : weightSum (degreeMass A) (degreeMass A) (resistance A) =
      weightSum (degreeMass B) (degreeMass B) (resistance B) := by
    unfold weightSum
    simp_rw [hd,hr]
    change (∑i,∑j,w (e i) (e j))=∑i,∑j,w i j
    calc
      _ = ∑i,∑j,w (e i) j := Finset.sum_congr rfl fun i _ ↦ e.sum_comp (w (e i))
      _ = _ := e.sum_comp (fun i ↦ ∑j,w i j)
  rw [kemeny_eq_weighted_resistance,kemeny_eq_weighted_resistance]
  simp only [weightedK,weightedNumerator,hs,hm]

/-- In particular, a graph competitor may be pulled back along any
vertex bijection, exactly matching a fixed-vertex global maximum. -/
theorem randomTarget_graphIso (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : G.Connected) (hH : H.Connected)
    (e : G ≃g H) (x : V) (y : W) :
    randomTarget (ofGraph G hG) x=randomTarget (ofGraph H hH) y := by
  refine randomTarget_equiv_conductance _ _ e.toEquiv ?_ x y
  intro i j
  change (if G.Adj i j then (1:ℝ) else 0)=(if H.Adj (e i) (e j) then 1 else 0)
  simp only [e.map_adj_iff]

#print axioms randomTarget_equiv_conductance
#print axioms randomTarget_graphIso
end KiwiLean.S0007.Electrical

````
