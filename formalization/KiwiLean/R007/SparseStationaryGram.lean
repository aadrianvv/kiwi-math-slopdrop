import KiwiLean.R007.CausalRealization
import KiwiLean.R007.SurvivalGram
/-! An actual sparse collection of n stationary observations, with Gram row sum bounded by 2. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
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

theorem sparse_normsum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (n : ℕ) (nn : 0<n) :
    let p := fun i : Fin n => 8*n*i.val
    let z := fun i : Fin n => (hidden 0).load (p i)
    let X := fun i : Fin n => J (z i)
    ‖∑ i, X i‖^2 ≤ 2*n := by
  intro p z X
  have np : (0:ℝ) < n := by exact_mod_cast nn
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

#print axioms sparse_normsum
end KiwiLean.R007.Gaussian
