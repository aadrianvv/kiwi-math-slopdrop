# S0007 global barbell: actual graph cut witness, explicit best-edge bounds, exact objective drafts

Source-only continuation; none of these modules have yet been strictly compiled. The actual witness retains the canonical quotient tree and its individual cut mass values, the explicit stability lemma constrains best cut and active size at n>=10^40; the barbell objective draft connects the actual network to the parameter optimizer. No global proof badge is justified yet.

## HeavyObjectiveWitness.lean (unchecked)

````lean
import KiwiLean.S0007.HeavyObjective

/-! Source-only continuation for S0007's global stability step. Retain the
actual quotient tree and its individual cut mass values, instead of throwing
them away in the scalar global bound. This is a draft pending strict replay. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Nontrivial V] in
private lemma graph_mass_witness (hc : G.Connected) (i : V) :
    degreeMass (ofGraph G hc) i=(G.degree i:ℝ) := by
  change (∑ j, if G.Adj i j then (1:ℝ) else 0)=_
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp

/-- All objects are the canonical heavy-edge components of this very graph.
In particular the sum is over *actual* distinct edges of a quotient tree,
and a near-maximal cut therefore determines two actual disjoint dense cells. -/
theorem actual_tree_cut_witness (hc : G.Connected) (x : V) (h : ℕ) (hh : 0<h) :
    let Q := (heavyGraph G h).ConnectedComponent
    let f : V → Q := clusterMap G h
    let a : Q → ℝ := fun q ↦ (activeSize G h q:ℝ)
    let s : ℝ := ∑ q,a q
    let n : ℝ := Fintype.card V
    let H : ℝ := h
    let k : ℝ := ∑ q : Q,(activeFlag G h q:ℝ)
    let w : V → ℝ := fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0
    let W := pushWeight f w
    let M := volume (ofGraph G hc)
    ∃ (T : SimpleGraph Q) (dT : DecidableRel T.Adj),
      letI := dT
      T.IsTree ∧ (T.edgeFinset.card:ℝ)+1=n-s+k ∧
      0≤s ∧ s≤n ∧ 0≤k ∧ H*k≤s ∧ 0<M ∧ M≤n^2 ∧
      (∀ q,0≤a q ∧ 0≤W q ∧ W q≤(a q)^2) ∧ weightMass W≤M ∧
      (∀ i j, H*(G.dist i j:ℝ) ≤ H*(T.dist (f i) (f j):ℝ)+6*s) ∧
      (∀ e∈T.edgeFinset, 0≤massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M ∧
        massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M≤s^2/8) ∧
      randomTarget (ofGraph G hc) x ≤
        (∑ e∈T.edgeFinset, massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M)+
        n^2*H+3*n^3/H := by
  classical
  let Q := (heavyGraph G h).ConnectedComponent
  let f : V → Q := clusterMap G h
  let a : Q → ℝ := fun q ↦ (activeSize G h q:ℝ)
  let s : ℝ := ∑ q,a q
  let n : ℝ := Fintype.card V
  let H : ℝ := h
  let k : ℝ := ∑ q : Q,(activeFlag G h q:ℝ)
  let w : V → ℝ := fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0
  let l : V → ℝ := fun i ↦ if h≤G.degree i then 0 else (G.degree i:ℝ)
  let d := degreeMass (ofGraph G hc)
  let M := weightMass d
  let R := resistance (ofGraph G hc)
  have he : d=w+l := by
    funext i; simp only [d,graph_mass_witness,w,l,Pi.add_apply]
    split <;> simp
  have hw (i) : 0≤w i := by dsimp [w]; split <;> positivity
  have hl (i) : 0≤l i := by dsimp [l]; split <;> positivity
  have ha (q) : 0≤a q := Nat.cast_nonneg _
  have sp : 0≤s := sum_nonneg fun q _ ↦ ha q
  have Hp : 0<H := by exact_mod_cast hh
  have np : 0≤n := Nat.cast_nonneg _
  have mpos : 0<M := volume_pos _
  have ltN (i) : (G.degree i:ℝ)≤n := by exact_mod_cast (G.degree_lt_card_verts i).le
  have hM : M≤n^2 := by
    calc
      _ = ∑ i,(G.degree i:ℝ) := by simp [M,weightMass,d,graph_mass_witness]
      _ ≤ ∑ _i : V,n := Finset.sum_le_sum fun i _ ↦ ltN i
      _ = n^2 := by simp [n,pow_two]
  have hL : weightMass l ≤ n*H := by
    calc
      _ ≤ ∑ _i : V,H := Finset.sum_le_sum fun i _ ↦ by
        dsimp [l]; split
        · exact Hp.le
        · rename_i hn; exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hn))
      _ = _ := by simp [n]
  have counts := contracted_counts G h
  have cnt : (Fintype.card Q:ℝ)+s=n+k := by
    dsimp [s,n,k,a]; exact_mod_cast counts.1
  have kbd : H*k≤s := by dsimp [H,k,s,a]; exact_mod_cast counts.2.1
  have sn : s≤n := by dsimp [s,a,n]; exact_mod_cast counts.2.2
  obtain ⟨T,ht,hd⟩ := heavy_metric_tree G h hc hh
  have err (i j) : R i j - (T.dist (f i) (f j):ℝ) ≤ 6*s/H := by
    apply (le_div_iff₀ Hp).2
    have hc' : H*(G.dist i j:ℝ)≤H*(T.dist (f i) (f j):ℝ)+6*s := by
      dsimp [H,s,a,f]; exact_mod_cast hd i j
    have hr := mul_le_mul_of_nonneg_left (resistance_le_graph_distance G hc i j) Hp.le
    change H*R i j ≤ _ at hr
    nlinarith only [hc',hr]
  have wbd (q : Q) : pushWeight f w q≤(a q)^2 := by
    have hsum : pushWeight f w q=∑ i∈clusterFiber G h q,w i := by
      simp [pushWeight,clusterFiber,Finset.sum_filter,f]
    rw [hsum]
    by_cases hact : clusterActive G h q
    · have hsize : a q = (clusterFiber G h q).card := by simp [a,activeSize,hact]
      rw [hsize,pow_two]
      calc
        _ ≤ ∑ _i∈clusterFiber G h q,((clusterFiber G h q).card:ℝ) :=
          Finset.sum_le_sum fun i hi ↦ by
            dsimp [w]; split
            · rename_i hh'
              have hs := card_le_card (heavy_neighbors_in_fiber G h i hh')
              rw [(mem_clusterFiber G h).1 hi] at hs
              exact_mod_cast hs
            · positivity
        _ = _ := by simp
    · have z (i) (hi : i∈clusterFiber G h q) : w i=0 := by
        have hni : ¬h≤G.degree i := fun hi' ↦ hact ⟨i,hi,hi'⟩
        simp [w,hni]
      rw [Finset.sum_eq_zero z]; positivity
  have wmass : weightMass (pushWeight f w) ≤ M := by
    rw [pushWeight_total]
    change weightMass w ≤ weightMass d
    rw [he,weightMass_add]
    linarith [show 0≤weightMass l from sum_nonneg (fun i _ ↦ hl i)]
  have wqp q : 0≤pushWeight f w q := sum_nonneg fun i _ ↦ by
    split <;> first | exact hw i | rfl
  have htcount : (T.edgeFinset.card:ℝ)+1=n-s+k := by
    have hc' : (T.edgeFinset.card:ℝ)+1=Fintype.card Q := by exact_mod_cast ht.card_edgeFinset
    linarith only [hc',cnt]
  have kp : 0≤k := Finset.sum_nonneg fun q _ ↦ Nat.cast_nonneg _
  have distbd (i j) : H*(G.dist i j:ℝ)≤H*(T.dist (f i) (f j):ℝ)+6*s := by
    dsimp [H,s,a,f]; exact_mod_cast hd i j
  let W := pushWeight f w
  have pos (L : Finset Q) : 0≤massOn W L := by
    rw [massOn_sum]; exact sum_nonneg fun q _ ↦ wqp q
  have individual (e : Sym2 Q) :
      0≤massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M ∧
        massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M≤s^2/8 := by
    refine ⟨div_nonneg (mul_nonneg (pos _) (pos _)) mpos.le,?_⟩
    have hh := cut_budget_of_clusters a W ha wqp wbd wmass (rootSide T (f x) e)
    apply (div_le_iff₀ mpos).2
    simpa [s,mul_assoc,mul_comm,mul_left_comm] using hh
  have hm' : 0 < weightMass (w+l) := he ▸ mpos
  have wle := projected_cut_sum T ht (f x) w l hw hl f R
    (6*s/H) n (by positivity) np err (fun i j ↦ (resistance_lt_card G hc i j).le) hm'
  rw [← he] at wle
  have wle' : weightedK d R ≤
      (∑ e∈T.edgeFinset,massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M)+
          (6*s/H)*M/2+n*weightMass l := by
    simpa only [W,M,Finset.sum_div] using wle
  have e₂ := mul_le_mul_of_nonneg_left hL np
  have e₃ : s*M ≤ n^3 := by
    calc
      _ ≤ n*(n^2) := mul_le_mul sn hM mpos.le np
      _ = _ := by ring
  have ej : (6*s/H)*M/2 ≤ 3*n^3/H := by
    field_simp [Hp.ne']; nlinarith only [e₃]
  refine ⟨T,Classical.decRel _,ht,htcount,sp,sn,kp,kbd,mpos,hM,
    fun q ↦ ⟨ha q,wqp q,wbd q⟩,wmass,distbd,fun e _ ↦ individual e,?_⟩
  rw [kemeny_eq_weighted_resistance]
  change weightedK d R≤_
  nlinarith only [wle',e₂,ej]

#print axioms actual_tree_cut_witness
end
end KiwiLean.S0007

````

## ExplicitCutStability.lean (unchecked)

````lean
import KiwiLean.S0007.CutStability

/-! Explicit quantitative bridge for the global Kemeny maximizer proof.
Use q = n^(1/4) instead of fractional real powers, keeping all estimates
polynomial. This source is not yet strict-checked. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {E : Type*} [DecidableEq E]

/-- The actual quotient edge sum forces the total active size and the
best distinct edge cut into a small neighborhood. The fourth-root parameter
avoids a convergence or compactness premise. -/
theorem explicit_best_cut {q n H s k K : ℝ} (F : Finset E) (u : E → ℝ)
    (hq : 10^10 ≤ q) (hn : n=q^4)
    (hH : q^2≤H) (hH' : H≤q^2+1)
    (hs : 0≤s) (hsn : s≤n) (hk : 0≤k) (hks : H*k≤s)
    (ht : (F.card:ℝ)+1=n-s+k)
    (hu : ∀ e∈F,0≤u e ∧ u e≤s^2/8)
    (hlower : n^3/54-n^2/3≤K)
    (hupper : K≤(∑ e∈F,u e)+n^2*H+3*n^3/H) :
    |s-2*n/3|≤13*q^3 ∧
    (32/100:ℝ)*n≤F.card ∧ (F.card:ℝ)≤(34/100:ℝ)*n ∧
    ∃ e∈F, s^2/8-u e≤22*q^6 := by
  let t : ℝ := F.card
  let B := s^2/8
  let A := ∑ e∈F,u e
  have qpos : 0<q := by positivity
  have qone : 1≤q := by linarith
  have q2pos : 0<q^2 := sq_pos_of_pos qpos
  have npos : 0<n := by rw [hn]; positivity
  have Hpos : 0<H := q2pos.trans_le hH
  have Bpos : 0≤B := by dsimp [B]; positivity
  have qt : q^2*k≤n := (mul_le_mul_of_nonneg_right hH hk).trans (hks.trans hsn)
  -- q² k ≤ q⁴ ⇒ k ≤ q², after one exact division.
  have kbd' : k≤q^2 := by
    rw [hn] at qt
    apply (mul_le_mul_left q2pos).mp
    nlinarith only [qt]
  have sumBound : A≤t*B := by
    dsimp [A,t,B]
    simpa using sum_le_sum (fun e he ↦ (hu e he).2)
  have tbd : t≤n-s+k := by dsimp [t]; linarith only [ht]
  have tBbd : t*B≤(n-s)*B+q^10/8 := by
    have kb := mul_le_mul kbd' (pow_le_pow_left₀ hs hsn 2)
      (sq_nonneg s) (sq_nonneg q)
    rw [hn] at kb
    dsimp [B]
    nlinarith only [mul_le_mul_of_nonneg_right tbd (sq_nonneg s),kb]
  have hdvd : n^3/H≤q^10 := by
    apply (div_le_iff₀ Hpos).2
    rw [hn]
    have hmul := mul_le_mul_of_nonneg_right hH (show 0≤q^10 by positivity)
    nlinarith only [hmul]
  have hq8_10 : q^8≤q^10 := by
    have h := mul_le_mul_of_nonneg_right (show 1≤q^2 by nlinarith [sq_nonneg (q-1)])
      (show 0≤q^8 by positivity)
    nlinarith only [h]
  have err : n^2*H+3*n^3/H≤5*q^10 := by
    have hmul := mul_le_mul_of_nonneg_left hH' (sq_nonneg n)
    rw [hn] at hmul
    nlinarith only [hmul,hdvd,hq8_10]
  have lowloss : n^2/3≤q^10/3 := by rw [hn]; nlinarith only [hq8_10]
  have shapeIdentity : n^3/54-(n-s)*B=(3*s-2*n)^2*(3*s+n)/216 := by dsimp [B]; ring
  have shape_nonneg : 0≤n^3/54-(n-s)*B := by rw [shapeIdentity]; positivity
  have shapeGap : n^3/54-(n-s)*B≤7*q^10 := by
    nlinarith only [hlower,hupper,sumBound,tBbd,err,lowloss]
  have edgeGap : t*B-A≤7*q^10 := by
    nlinarith only [hlower,hupper,tBbd,err,lowloss,shape_nonneg]
  have hsquare : (s-2*n/3)^2≤168*q^6 := by
    have h := mul_nonneg (sq_nonneg (3*s-2*n)) (show 0≤3*s by positivity)
    have h' : (3*s-2*n)^2*n≤1512*q^10 := by
      nlinarith only [shapeGap,shapeIdentity,h]
    have rel : (s-2*n/3)^2*q^4≤168*q^6*q^4 := by rw [hn] at h'; nlinarith only [h']
    exact (mul_le_mul_right (show 0<q^4 by positivity)).mp rel
  have habs : |s-2*n/3|≤13*q^3 := by
    have hs' : |s-2*n/3|^2=(s-2*n/3)^2 := sq_abs _
    nlinarith only [hsquare,hs',abs_nonneg (s-2*n/3),show 0≤13*q^3 by positivity]
  have hq3small : 13*q^3≤n/1000 := by
    rw [hn]
    have hh := mul_le_mul_of_nonneg_right (show 13000≤q by linarith) (show 0≤q^3 by positivity)
    nlinarith only [hh]
  have hq2small : q^2≤n/1000 := by
    rw [hn]
    have hh := mul_le_mul_of_nonneg_right (show 1000≤q^2 by nlinarith [sq_nonneg (q-1000)]) (sq_nonneg q)
    nlinarith only [hh]
  have hone : 1≤n/1000 := by rw [hn]; nlinarith [sq_nonneg (q^2-1000)]
  have tlow : (32/100:ℝ)*n≤t := by
    have hh := (abs_le.mp habs).2
    dsimp [t] at *; linarith only [ht,hk,hh,hq3small,hone,npos]
  have thigh : t≤(34/100:ℝ)*n := by
    have hh := (abs_le.mp habs).1
    dsimp [t] at *; linarith only [ht,kbd',hh,hq2small,hq3small,npos]
  have tpos : 0<t := by linarith
  have hF : F.Nonempty := card_pos.mp (by exact_mod_cast (show (0:ℝ)<(F.card:ℝ) from tpos))
  obtain ⟨e,he,hgap⟩ := near_saturating_tree_edge F hF u B (7*q^10) edgeGap
  have target : 7*q^10/t≤22*q^6 := by
    apply (div_le_iff₀ tpos).2
    have hh := mul_le_mul_of_nonneg_right tlow (show 0≤22*q^6 by positivity)
    rw [hn] at hh
    nlinarith only [hh,show 0≤q^10 by positivity]
  exact ⟨habs,tlow,thigh,e,he,hgap.trans target⟩

#print axioms explicit_best_cut
end
end KiwiLean.S0007

````

## BarbellObjective.lean (unchecked)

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
  have hn := split_numerator (degreeMass J) (resistance J) (resistance_symm J)
  simp_rw [dl,dr,join_resistance_left,join_resistance_right,all_clique_res,rr] at hn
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
  let L : Finset (Fin (q+1)) := if h : 0<i.val then {⟨i.val-1,by omega⟩} else ∅
  let U : Finset (Fin (q+1)) := if h : i.val<q then {⟨i.val+1,by omega⟩} else ∅
  have hn : (SimpleGraph.pathGraph (q+1)).neighborFinset i=L∪U := by
    ext j
    rw [SimpleGraph.mem_neighborFinset,SimpleGraph.pathGraph_adj]
    dsimp [L,U]; split_ifs <;> simp [Fin.ext_iff] <;> omega
  have hd : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro j hL hU
    dsimp [L] at hL; dsimp [U] at hU
    split_ifs at hL hU <;> simp_all [Fin.ext_iff] <;> omega
  rw [ofGraph_degreeMass_nat,← SimpleGraph.card_neighborFinset_eq_degree,hn,Finset.card_union_of_disjoint hd]
  have e0 : (i=(0:Fin (q+1))) ↔ i.val=0 := by simp [Fin.ext_iff]
  have e1 : i=Fin.last q ↔ i.val=q := by simp [Fin.ext_iff]
  simp only [Cut.cutDelta,e0,e1,Nat.cast_add]
  dsimp [L,U]
  split_ifs <;> simp_all <;> omega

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
    rw [join_unit_degree_right,joined_clique_degree]
  have dp (i : Fin (q+1)) : degreeMass J (.inl (.inr i))=2 := by
    simpa [J,positiveBarbell,insertMiddle,join_unit_degree_left,join_unit_degree_right,Cut.cutDelta]
      using attached_path_degree q i
  have aa (i j : Fin (a+1)) : resistance J (.inl (.inl i)) (.inl (.inl j))=cliqueResistance a i j := by
    simp only [J,positiveBarbell,insertMiddle,unitJoin,join_resistance_left,all_clique_res]
  have bb (i j : Fin (b+1)) : resistance J (.inr i) (.inr j)=cliqueResistance b i j := by
    simp only [J,positiveBarbell,insertMiddle,unitJoin,join_resistance_right,all_clique_res]
  have pp (i j : Fin (q+1)) : resistance J (.inl (.inr i)) (.inl (.inr j))=|(i.val:ℝ)-j.val| := by
    simp only [J,positiveBarbell,insertMiddle,unitJoin,join_resistance_left,join_resistance_right,
      comparatorPathNetwork,path_resistance]
  have er (j : Fin (b+1)) : resistance (completeNetwork (Fin (b+1))) 0 j=cliqueTerminalDist b j := by
    rw [resistance_symm,endpoint_res]
  have ap (i : Fin (a+1)) (j : Fin (q+1)) :
      resistance J (.inl (.inl i)) (.inl (.inr j))=cliqueTerminalDist a i+(j.val:ℝ)+1 := by
    simp [J,positiveBarbell,insertMiddle,unitJoin,join_resistance_left,join_resistance_cross,
      endpoint_res,comparatorPathNetwork,path_resistance,abs_of_nonneg (Nat.cast_nonneg j.val)]
    ring
  have pb (i : Fin (q+1)) (j : Fin (b+1)) :
      resistance J (.inl (.inr i)) (.inr j)=(((q+1:ℕ):ℝ)-i.val)+cliqueTerminalDist b j+0 := by
    have hi : (i.val:ℝ)≤q := by exact_mod_cast (show i.val≤q by omega)
    simp [J,positiveBarbell,insertMiddle,unitJoin,join_resistance_right,join_resistance_cross,
      er,comparatorPathNetwork,path_resistance,abs_of_nonpos (sub_nonpos.mpr hi)]
    ring
  have ab (i : Fin (a+1)) (j : Fin (b+1)) :
      resistance J (.inl (.inl i)) (.inr j)=cliqueTerminalDist a i+cliqueTerminalDist b j+(((q+1:ℕ):ℝ)+1) := by
    simp [J,positiveBarbell,insertMiddle,unitJoin,join_resistance_cross,endpoint_res,er,
      comparatorPathNetwork,path_resistance,abs_of_nonneg (Nat.cast_nonneg q)]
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
  letI : DecidableRel H.Adj := dH
  let G := H.comap e.symm
  let f : G ≃g H := SimpleGraph.Iso.comap e.symm H
  let dG : DecidableRel G.Adj := Classical.decRel _
  letI : DecidableRel G.Adj := dG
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
      (direct_barbell_objective a b)
  | succ q =>
    let : Nontrivial ((Fin (a+1)⊕Fin (q+1))⊕Fin (b+1)) := ⟨⟨.inl (.inl 0),.inr 0,by simp⟩⟩
    apply realizes_on_card (positiveBarbell a b q) _ _ (by simp; omega) _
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

#print axioms recognized_maximizer_parameters
#print axioms barbell_parameter_realization
end
end KiwiLean.S0007.Electrical

````
