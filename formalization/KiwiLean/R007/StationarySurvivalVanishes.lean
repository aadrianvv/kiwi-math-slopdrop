import KiwiLean.R007.SparseStationaryGram
import KiwiLean.R007.SurvivalGram
import KiwiLean.R007.FiniteEndpointLaw
import KiwiLean.P4a.WindowGrid
/-! Literal stationary survival tends to zero, by a sparse independent-of-horizon monitoring bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped NNReal ENNReal RealInnerProductSpace Topology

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
  have normsq : ‖∑ i, X i‖^2 ≤ 2*n := sparse_normsum J n nn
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

#print axioms stationary_survival_vanishes
end KiwiLean.R007.Gaussian
