import KiwiLean.R007.ReferenceRatio
import KiwiLean.R007.SurvivalGram
/-! The shared exponent in the stationary/finite pin-transfer theorem is
strictly positive. A sparse deterministic grid makes the aggregate of its
N observations have L² norm at most √(2N). Gaussian marginal
anti-concentration then rules out a nonvanishing survival mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped NNReal ENNReal RealInnerProductSpace Topology

private theorem cusp_far (n : ℕ) {y : ℝ} (hn : 0 < n) (hy : 8*(n:ℝ) ≤ |y|) :
    covariance y ≤ 1/n := by
  let u := |y|/2
  have H : 4*(n:ℝ) ≤ u := by dsimp [u];linarith
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have nq : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have U : 1 ≤ u := by linarith
  have b := Real.pow_div_factorial_le_exp (show 0 ≤ u by linarith) 2
  norm_num at b
  change (1+u)*exp (-|y|/2) ≤ 1/n
  rw [show -|y|/2 = -u by dsimp [u];ring,exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) np,one_mul]
  have mu := mul_le_mul_of_nonneg_left H (le_trans zero_le_one U)
  have mv := mul_le_mul_of_nonneg_left U np.le
  nlinarith

theorem stationary_survival_vanishes {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    Tendsto (fun t => P.real (window (state J hidden) readout (grid t) 0)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  let e := ε/2
  have ep : 0 < e := by dsimp [e];positivity
  obtain ⟨n,B⟩ := exists_nat_gt ((2:ℝ)/e^4)
  have np : (0:ℝ) < n := lt_trans (by positivity) B
  have nn : 0 < n := by exact_mod_cast np
  let p := fun i : Fin n => 8*n*i.val
  let z := fun i : Fin n => (hidden 0).load (p i)
  let X := fun i : Fin n => J (z i)
  have normsq : ‖∑ i, X i‖^2 ≤ 2*n := by
    rw [←real_inner_self_eq_norm_sq,sum_inner]
    simp_rw [inner_sum]
    have h (i j : Fin n) : ⟪X i,X j⟫ ≤ (if i=j then 1 else 0)+1/(n:ℝ) := by
      rw [show ⟪X i,X j⟫ = covariance ((p j:ℝ)-(p i:ℝ)) from (J.inner_map_map _ _).trans (hidden_position _ _)]
      split_ifs with h
      · subst j
        simp [covariance,np.le]
      rw [zero_add]
      apply cusp_far n nn
      have E : ((p j:ℝ)-(p i:ℝ)) = 8*(n:ℝ)*((j.val:ℝ)-(i.val:ℝ)) := by simp [p];ring
      rw [E,abs_mul,abs_of_nonneg (by positivity : 0≤8*(n:ℝ))]
      apply le_mul_of_one_le_right (by positivity)
      rcases lt_or_gt_of_ne h with h|h
      · have d : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
        rw [abs_of_nonneg (by linarith : 0 ≤ (j.val:ℝ)-(i.val:ℝ))];linarith
      · have d : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
        rw [abs_of_nonpos (by linarith : (j.val:ℝ)-(i.val:ℝ) ≤ 0)];linarith
    calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i=j then 1 else 0)+1/(n:ℝ)) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _=>h i j))
      _ = 2*n := by simp [Finset.sum_add_distrib,nsmul_eq_mul,np.ne'];ring
  have strict : ‖∑ i, X i‖ < (n:ℝ)*e^2 := by
    have d := (div_lt_iff₀ (show 0 < e^4 by positivity)).mp B
    have dn := mul_lt_mul_of_pos_left d np
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith only [dn,normsq]
  filter_upwards [eventually_ge_atTop (8*(n:ℝ)*n)] with T hT
  let A := window (state J hidden) readout (grid T) 0
  have ma : MeasurableSet A := window_meas (state_meas J hidden)
    (measurable_pi_apply (0:Fin 2)) _ _
  have lawX (i : Fin n) : HasLaw ⇑(X i) (gaussianReal 0 1) P := by
    have h : ‖z i‖₊^2 = (1:ℝ≥0) := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_pow,coe_nnnorm,NNReal.coe_one,←real_inner_self_eq_norm_sq]
      rw [show ⟪z i,z i⟫ = covariance ((p i:ℝ)-(p i:ℝ)) from hidden_position _ _, sub_self]
      norm_num [covariance]
    simpa only [X,h] using law (z i)
  have inh (i : Fin n) (w : Ω) (hw : w∈A) : X i w ≤ 0 := by
    have h := hw (p i : ℚ)
    have pt : (p i:ℝ) ≤ T := by
      apply le_trans _ hT
      simp only [p,Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le) (by positivity)
    simpa [X,z,grid,Rat.cast_natCast,min_eq_right pt,max_eq_right (Nat.cast_nonneg (p i)),readout,state] using h
  have bound := (survival_gram_bound X ma lawX inh ep).trans_lt strict
  have wee : P.real A-e < e := by
    apply lt_of_mul_lt_mul_left (a := (n:ℝ)*e) _ (mul_pos np ep).le
    convert bound using 1 <;> ring
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
  change P.real A < ε
  dsimp [e] at wee;linarith
theorem matched_positive_prefactors {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {I : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q) :
    let F := fun t => P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0}
    let G := fun t => Q.real (window (state I hidden) readout (grid t) 0)
    ∃ θ C D : ℝ, 0 < θ ∧ 0 < C ∧ 0 < D ∧
      Tendsto (fun t => exp (θ*t)*F t) atTop (𝓝 C) ∧
      Tendsto (fun t => exp (θ*t)*G t) atTop (𝓝 D) ∧
      Tendsto (fun t => F t/G t) atTop (𝓝 (C/D)) := by
  obtain ⟨θ,C,D,hθ,hC,hD,f,g,z⟩ := finite_to_stationary_ratio law law'
  refine ⟨θ,C,D,lt_of_le_of_ne hθ ?_,hC,hD,f,g,z⟩
  rintro rfl
  simp only [zero_mul,exp_zero,one_mul] at g
  exact hD.ne' (tendsto_nhds_unique g (stationary_survival_vanishes law'))

#print axioms matched_positive_prefactors
#print axioms stationary_survival_vanishes
end KiwiLean.R007.Gaussian
