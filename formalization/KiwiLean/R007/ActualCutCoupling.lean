import KiwiLean.R007.RoundingMSE
import KiwiLean.R007.ArrayCuts
/-! Identifies the endpoint L² estimate with the original Durfee
capped sums, not merely a statistic of convenient proxy variables. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter

def meshWeight (k i:ℕ) : ℝ := min 1 ((k:ℝ)/((i:ℝ)+1))
def meshStep (M:ℝ) (i:ℕ) : ℝ := ((i:ℝ)+1)/M
def roundWing {d:ℕ} (M:ℝ) (x:Fin d→ℝ) (i:Fin d) := rounded (meshStep M i.val) (x i)
def expCut {d:ℕ} (k:ℕ) (x:Fin d→ℝ) : ℝ := ∑i,meshWeight k i.val*x i

@[fun_prop] theorem measurable_roundWing {d:ℕ} (M:ℝ) : Measurable (@roundWing d M) := by
  apply Measurable.of_eval; intro i;exact (measurable_rounded _).comp (measurable_pi_apply i)

theorem true_two_wing_law (M:ℝ) (hM:0<M) (d:ℕ) :
    ((expNoise d).prod (expNoise d)).map (Prod.map (roundWing M) (roundWing M)) =
      pairLaw (boltzTilt M hM) d := by
  have P : (expNoise d).map (roundWing M) = wingLaw (boltzTilt M hM) d := by
    change (expNoise d).map (fun x i=>rounded (((i.val:ℝ)+1)/M) (x i)) = blockLaw (fun i=>geomSuccess (boltzTilt M hM) i.val)
    simpa only [Nat.zero_add] using boltzmann_round_coupling M hM 0 d
  rw [←Measure.map_prod_map _ _ (measurable_roundWing _) (measurable_roundWing _),P];rfl

theorem mesh_product (M:ℝ) (k i:ℕ) :
    meshWeight k i * meshStep M i = ((min k (i+1):ℕ):ℝ)/M := by
  have H : 0<(i:ℝ)+1 := by positivity
  have E : meshWeight k i = ((min k (i+1):ℕ):ℝ)/((i:ℝ)+1) := by
    unfold meshWeight
    push_cast
    rw [←min_div_div_right H.le,div_self H.ne']; exact min_comm _ _
  rw [E,meshStep]
  field_simp

theorem actual_cut_error {d:ℕ} (M:ℝ) (k:ℕ) (x:Fin d→ℝ) :
    expCut k x-(cappedMass k (roundWing M x):ℝ)/M =
      rowLoss (fun i=>meshStep M i.val) (fun i=>meshWeight k i.val) x := by
  unfold expCut cappedMass rowLoss roundingLoss roundWing
  push_cast
  rw [sum_div,←sum_sub_distrib]
  apply sum_congr rfl;intro i _
  rw [mul_sub,←mul_assoc,mesh_product]
  push_cast;ring

def signedCutError {d:ℕ} (M:ℝ) (k:ℕ) (z:(Fin d→ℝ)×(Fin d→ℝ)) : ℝ :=
  (expCut k z.1-expCut k z.2)-
    ((cappedMass k (roundWing M z.1):ℝ)-(cappedMass k (roundWing M z.2):ℝ))/M

theorem signedCutError_eq {d:ℕ} (M:ℝ) (k:ℕ) (z:(Fin d→ℝ)×(Fin d→ℝ)) :
    signedCutError M k z =
      rowLoss (fun i=>meshStep M i.val) (fun i=>meshWeight k i.val) z.1 -
      rowLoss (fun i=>meshStep M i.val) (fun i=>meshWeight k i.val) z.2 := by
  rw [←actual_cut_error,←actual_cut_error,signedCutError];ring

theorem true_capped_tests_mse (M:ℝ) (hM:0<M) (d k:ℕ) :
    (∫z:(Fin d→ℝ)×(Fin d→ℝ),(signedCutError M k z)^2 ∂(expNoise d).prod (expNoise d)) ≤
      (d:ℝ)*(k:ℝ)^2/(2*M^2) := by
  simp_rw [signedCutError_eq]
  exact capped_rounding_mse M hM d k

theorem true_capped_tests_tail (M:ℝ) (hM:0<M) (d k:ℕ) (ε:ℝ) (hε:0<ε) :
    ε^2*((expNoise d).prod (expNoise d)).real {z | ε ≤ |signedCutError M k z|} ≤
      (d:ℝ)*(k:ℝ)^2/(2*M^2) := by
  let μ:Measure ((Fin d→ℝ)×(Fin d→ℝ)) := (expNoise d).prod (expNoise d)
  let f:=rowLoss (fun i:Fin d=>meshStep M i.val) (fun i=>meshWeight k i.val)
  have L : MemLp f 2 (expNoise d) := rowLossLp _ _ (fun i=>by dsimp [meshStep];positivity)
      (fun i=>le_min (by norm_num) (by positivity))
  have A : MemLp (signedCutError M k) 2 μ := by
    have H := (L.comp_fst (expNoise d)).sub (L.comp_snd (expNoise d))
    exact (memLp_congr_ae (ae_of_all _ fun z=>(signedCutError_eq M k z))).mpr H
  have B := mul_meas_ge_le_integral_of_nonneg (μ:=μ) (ae_of_all _ fun z=>sq_nonneg (signedCutError M k z))
       A.integrable_sq (ε^2)
  have E : {z:(Fin d→ℝ)×(Fin d→ℝ) | ε^2 ≤ (signedCutError M k z)^2} =
      {z | ε≤|signedCutError M k z|} := by
    ext z
    change ε^2≤(signedCutError M k z)^2 ↔ _
    rw [←sq_abs (signedCutError M k z)]
    exact sq_le_sq₀ hε.le (abs_nonneg _)
  rw [E] at B
  exact B.trans (true_capped_tests_mse M hM d k)

#print axioms true_two_wing_law
#print axioms true_capped_tests_mse
#print axioms true_capped_tests_tail
end KiwiLean.R007.BlockFourier
