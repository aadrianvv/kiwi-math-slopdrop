import KiwiLean.R007.ExactWeakBridgeCore
/-! Genuine compact two-area bridge for varying outside probability
spaces, even if all outside coordinates and both residuals are
correlated.  This is the finite-dimensional kernel used before
removing the distinguished late mesh cells. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal BoundedContinuousFunction

theorem compact_two_geometric_bridge {E Ω':Type*}{Ω:ℕ→Type*}
    [TopologicalSpace E][MeasurableSpace E][BorelSpace E]
    [∀j,MeasurableSpace (Ω j)][MeasurableSpace Ω']
    (μ:∀j,Measure (Ω j))[∀j,IsProbabilityMeasure (μ j)](ν:Measure Ω')[IsProbabilityMeasure ν]
    (X:∀j,Ω j→E)(Z:Ω'→E)(weak:TendstoInDistribution X atTop Z μ ν)
    (a b:ReserveSequence)(T U:∀j,Ω j→ℕ)(hmT:∀j,Measurable (T j))(hmU:∀j,Measurable (U j))
    (u v:C(E,ℝ))(F:E→ᵇℝ)(K:Set ℝ)(kc:IsCompact K)
    (gl:∀ᶠ j in atTop,∀x,F (X j x)≠0→T j x≤a.target j ∧ U j x≤b.target j ∧
      latticePosition a j (T j x)=u (X j x) ∧ latticePosition b j (U j x)=v (X j x) ∧
      u (X j x)∈K ∧ v (X j x)∈K):
    Tendsto (fun j=>∫x,F (X j x)*((a.sd j*residualMass (a.law j) (a.target j) (T j x))*
                      (b.sd j*residualMass (b.law j) (b.target j) (U j x))) ∂μ j) atTop
      (𝓝 (∫z,F (Z z)*(normalDensity (u (Z z))*normalDensity (v (Z z))) ∂ν)):=by
  let G:E→ᵇℝ:=F*((boundedNormal.compContinuous u)*(boundedNormal.compContinuous v))
  let C:=normalDensity 0
  let W(s:ReserveSequence)(j r:ℕ):ℝ:=s.sd j*residualMass (s.law j) (s.target j) r
  have P(j):Integrable (fun x=>F (X j x)*(W a j (T j x)*W b j (U j x))) (μ j):=by
    refine Integrable.of_bound ?_ (‖F‖*(a.cap*b.cap)) ?_
    · exact (F.continuous.aemeasurable.comp_aemeasurable (weak.forall_aemeasurable j)).aestronglyMeasurable.mul
        ((((measurable_of_countable (W a j)).comp (hmT j)).aestronglyMeasurable).mul
         (((measurable_of_countable (W b j)).comp (hmU j)).aestronglyMeasurable))
    · apply ae_of_all;intro x
      simp only [norm_mul]
      exact mul_le_mul (F.norm_coe_le_norm _) (mul_le_mul (a.residual_cap _ _) (b.residual_cap _ _)
        (norm_nonneg (W b j (U j x))) ((norm_nonneg (W a j (T j x))).trans (a.residual_cap j (T j x)))) (by positivity) (norm_nonneg _)
  have Q(j):Integrable (fun x=>G (X j x)) (μ j):=Integrable.of_bound
    ((G.continuous.aemeasurable.comp_aemeasurable (weak.forall_aemeasurable j)).aestronglyMeasurable)
    ‖G‖ (ae_of_all _ fun x=>G.norm_coe_le_norm _)
  have H:=weak_bounded_observable μ ν X Z weak G
  change Tendsto _ _ (𝓝 (∫z,G (Z z) ∂ν))
  apply H.congr_dist
  apply Metric.tendsto_nhds.mpr;intro ε ep
  let B:=1+‖F‖*(|b.cap|+|C|)
  have bp:0<B:=by dsimp[B];positivity
  let h:=ε/(2*B)
  have hp:0<h:=div_pos ep (mul_pos (by norm_num) bp)
  filter_upwards [gl,exact_local_positions a K kc hp,exact_local_positions b K kc hp] with j hj ha hb
  have bound(x:Ω j):
      ‖F (X j x)*(W a j (T j x)*W b j (U j x))-G (X j x)‖≤h*B:=by
    change ‖F (X j x)*(W a j (T j x)*W b j (U j x))-
         F (X j x)*(normalDensity (u (X j x))*normalDensity (v (X j x)))‖≤_
    by_cases zero:F (X j x)=0
    · simp [zero];positivity
    obtain ⟨ft,fu,p,q,hu,hv⟩:=hj x zero
    have dA:=ha (T j x) ft (p ▸ hu);have dB:=hb (U j x) fu (q ▸ hv)
    rw [p] at dA;rw [q] at dB
    have du:|normalDensity (u (X j x))|≤|C|:=(normal_density_bound _).trans (le_abs_self C)
    have wb:|W b j (U j x)|≤|b.cap|:=(b.residual_cap j _).trans (le_abs_self _)
    have L:=lattice_product_error hp.le wb du dA dB
    rw [←mul_sub,norm_mul,Real.norm_eq_abs (r:=W a j (T j x)*W b j (U j x)-_)]
    have U:=mul_le_mul (F.norm_coe_le_norm (X j x)) L (abs_nonneg _) (norm_nonneg F)
    apply U.trans
    have h':‖F‖*(|C|+|b.cap|)≤B:=by dsimp[B];ring_nf;linarith
    nlinarith only [mul_le_mul_of_nonneg_left h' hp.le]
  have z:=norm_integral_le_of_norm_le_const (μ:=μ j) (ae_of_all _ bound)
  rw [integral_sub (P j) (Q j),probReal_univ,mul_one] at z
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,Real.dist_eq]
  exact z.trans_lt (by dsimp[h]; field_simp [bp.ne'];linarith)

#print axioms compact_two_geometric_bridge
end KiwiLean.R007.BlockFourier.MacroBridge
