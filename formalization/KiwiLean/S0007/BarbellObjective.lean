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
