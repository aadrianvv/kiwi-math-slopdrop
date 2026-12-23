import KiwiLean.S0012.StagePathEntropy
import KiwiLean.S0012.StageNoise
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! Positive annealed mass of good true rays. Reverse monotone convergence
passes uniformly through every finite stopped stage. Far visibility is
charged unconditionally and costs less than a quarter of the starting
marker's mass; it is not assumed independent of the chosen route. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem finiteStage_offroot (s : Schedule) (J : ℕ→ℕ) (k n : ℕ) {T : Tree} (h : T []≠s.marker n) :
    s.finiteStageMass J (k+1) n T=0 := by
  change (∑' v : Address,s.stageKernel J n v T*s.finiteStageMass J k (n+1) (below T v))=0
  simp only [fun v : Address=>s.stage_other_root J n v h,zero_mul,tsum_zero]

theorem good_from_inf_stages {a b : ℝ} (ha : 0<a) (hab : a<b) {s : ℕ} {T : Tree}
    (hT : T∈everyBallClean s) (hJ : ∀ n,s≤n→0<minimumChildren n)
    (hent : ∀ n,s≤n→b*(1+(entropyDepth (n+2):ℝ)) ≤ Real.log (minimumChildren n:ℝ))
    (hkeep : ∀ k,(1/2:ℝ≥0∞)≤keepingProduct k s)
    (hF : 0<⨅ k : ℕ,polynomialSchedule.finiteStageMass minimumChildren (k+1) s T) :
    0<polynomialSchedule.actualFlow T (Prod.mk T ⁻¹' goodPairs polynomialSchedule.actualFlow a) := by
  let S:=polynomialSchedule;let J:=minimumChildren
  let E:=fun k : ℕ=>S.stageRays J k s T
  have Eanti : Antitone E:=stageRays_nesting S J s T
  have he : (⋂ k : ℕ,E k)⊆(Prod.mk T ⁻¹' goodPairs S.actualFlow a) := fun _ h=>goodPairs_of_all_stages ha hab hJ hent hT h
  have Hp (k : ℕ) : (1/2:ℝ≥0∞)*(⨅ i : ℕ,S.finiteStageMass J (i+1) s T) ≤ S.actualFlow T (E k) := by
    have H:=genuine_stage_survival_lower hT J hJ k s le_rfl [] trivial (Nat.zero_le _)
    have hmass : (⨅ i : ℕ,S.finiteStageMass J (i+1) s T) ≤ S.finiteStageMass J k s T :=
      (iInf_le _ k).trans (S.finiteStageMass_anti J k s hJ T)
    exact (mul_le_mul' (hkeep _) hmass).trans (by simpa only [below_nil] using H)
  apply (lt_of_lt_of_le (ENNReal.mul_pos (by norm_num : (1/2:ℝ≥0∞)≠0) hF.ne') ?_).trans_le (measure_mono he)
  rw [Eanti.measure_iInter (fun k=>(S.measurableSet_stageRays J k s T).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  exact le_iInf Hp

theorem actual_positive_goodTree {a : ℝ} (ha : 0<a) (hM : a<Real.log baseMean) :
    0<gw offspring {T : Tree | 0<polynomialSchedule.actualFlow T (Prod.mk T ⁻¹' goodPairs polynomialSchedule.actualFlow a)} := by
  obtain ⟨b,hab,hb⟩:=exists_between hM
  let S:=polynomialSchedule;let J:=minimumChildren;let μ:=gw offspring
  have he:=shifted_entropy_budget (ha.trans hab) hb
  obtain ⟨N,hN⟩:=eventually_atTop.mp (he.and floor_star_large)
  obtain ⟨s,hN',h100,hs,hkeep⟩:=( (eventually_ge_atTop N).and ((eventually_ge_atTop 100).and (eventual_positive_stage_survival.and eventual_keep_budget))).exists
  have hJ (n) (hn:s≤n):0<J n := (hN n (hN'.trans hn)).2.2.2
  have hent (n) (hn:s≤n) := (hN n (hN'.trans hn)).1
  let f:=fun k : ℕ=>S.finiteStageMass J (k+1) s
  let p:=offspring {markerDegree s}
  have hp : 0<p := by rw [show p=offspring {markerDegree s} from rfl,marker_atom_mass];exact ENNReal.ofReal_pos.mpr (markerProb_pos s)
  have hpf : p≠∞:=measure_ne_top _ _
  have hf (k):Measurable (f k):=S.measurable_finiteStageMass J _ _
  have h0 (k T): f k T≤1:=S.finiteStageMass_le_one J _ _ hJ _
  have hani : Antitone f:=antitone_nat_of_succ_le (fun k T=>S.finiteStageMass_anti J (k+1) s hJ T)
  have hfin : (∫⁻ T,f 0 T ∂μ)≠∞:=ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono (h0 0)).trans_eq (by simp [μ]))
  have hlo (k : ℕ) : p*(3/4:ℝ≥0∞)≤∫⁻ T,f k T ∂μ := by
    change _≤∫⁻ T,f k T ∂gw offspring
    rw [star_condition offspring (markerDegree s) (hf k) (fun T h=>finiteStage_offroot S J k s h)]
    apply mul_le_mul_right
    have hA : atStar offspring (markerDegree s) (f k)≤1 :=
      (lintegral_mono (fun X=>h0 k (starRoot (markerDegree s) X))).trans_eq (by simp)
    exact (ENNReal.toReal_le_toReal (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)) (ne_top_of_le_ne_top ENNReal.one_ne_top hA)).mp (by norm_num;exact hs (k+1))
  have hinf : p*(3/4:ℝ≥0∞) ≤ ∫⁻ T, ⨅ k, f k T ∂μ := by
    rw [lintegral_iInf hf hani hfin];exact le_iInf hlo
  apply lt_of_le_of_ne (bot_le) (Ne.symm ?_)
  intro hzero
  change μ {T:Tree | 0<S.actualFlow T (Prod.mk T ⁻¹' goodPairs S.actualFlow a)}=0 at hzero
  have hbad : ∀ᵐ T ∂μ,¬0<S.actualFlow T (Prod.mk T ⁻¹' goodPairs S.actualFlow a) := ae_iff.mpr (by simpa only [not_not] using hzero)
  have hle : (∫⁻ T,⨅ k,f k T ∂μ) ≤ μ (everyBallClean s)ᶜ := by
    apply (le_trans _ (lintegral_indicator_one_le (everyBallClean s)ᶜ))
    apply lintegral_mono_ae
    filter_upwards [hbad] with T ht
    by_cases hT : T∈everyBallClean s
    · have hnot : ¬0<⨅k,f k T := fun h=>ht (good_from_inf_stages ha hab hT hJ hent hkeep h)
      rw [Set.indicator_of_notMem (show T∉(everyBallClean s)ᶜ from fun hc=>hc hT)]
      exact le_of_not_gt hnot
    · rw [Set.indicator_of_mem hT];exact (iInf_le _ 0).trans (h0 0 T)
  have hcontra := (hinf.trans hle).trans_lt (good_mass_start h100)
  have hh : p/4 ≤ p*(3/4:ℝ≥0∞) := by
    have hn : (4:ℝ≥0∞)⁻¹ ≤ 3/4 := by
      rw [div_eq_mul_inv]
      simpa only [one_mul] using mul_le_mul_left (show (1:ℝ≥0∞)≤3 by norm_num) (4:ℝ≥0∞)⁻¹
    rw [div_eq_mul_inv];exact mul_le_mul_right hn _
  exact hcontra.not_ge hh

#print axioms good_from_inf_stages
#print axioms actual_positive_goodTree
end
end KiwiLean.S0012
