import KiwiLean.P5d.GaussianMeshLimit

/-! A fourth moment is used only on the finite-dimensional Gaussian
limit, never on a walk increment. This removes any continuity or
existence hypothesis on a comparison process from tightness. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal
noncomputable section

variable {d m : ℕ} {a : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {X : Ω → ℕ → VectorD d}
    {G : ProbabilityMeasure (VectorD d)}

private def momentFour (G : ProbabilityMeasure (VectorD d)) :=
  ∫ x, ‖x‖^4 ∂(G : Measure (VectorD d))

private theorem fourth_tail (hg : IsGaussian (G : Measure (VectorD d))) (ha : 0 < a) :
    (G : Measure (VectorD d)).real {x | a ≤ ‖x‖} ≤ momentFour G / a^4 := by
  have hm : MemLp id ((4:ℕ) : ℝ≥0∞) (G : Measure (VectorD d)) :=
    IsGaussian.memLp_id _ _ (by norm_num)
  have hi : Integrable (fun x ↦ ‖x‖^4) (G : Measure (VectorD d)) :=
    hm.integrable_norm_pow'
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun x ↦ show 0 ≤ ‖x‖^4 by positivity)) hi (a^4)
  have hs : {x : VectorD d | a ≤ ‖x‖} ⊆ {x | a^4 ≤ ‖x‖^4} :=
    fun _ hx ↦ pow_le_pow_left₀ ha.le hx _
  apply (le_div_iff₀ (by positivity : 0 < a^4)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) (by positivity)).trans ht

private theorem grid_tail (hg : IsGaussian (G : Measure (VectorD d))) (ha : 0 < a) (m : ℕ) :
    (gridLaw G m : Measure (Fin (m+2) → VectorD d)).real (endpointLarge m a) ≤
      (momentFour G / a^4) * (1/((m:ℝ)+1)) := by
  let r := Real.sqrt (m+1:ℕ) * a
  have hr : 0 < r := by unfold r; positivity
  let E (b : Fin (m+1)) := {v : Fin (m+1) → VectorD d | r ≤ ‖v b‖}
  have hm (b : Fin (m+1)) : (packet G (m+1)).real (E b) ≤ momentFour G / r^4 := by
    have hb : MeasurableSet {v : VectorD d | r ≤ ‖v‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    exact ((measurePreserving_eval (fun _ : Fin (m+1) ↦ (G : Measure (VectorD d))) b).measureReal_preimage hb.nullMeasurableSet).trans_le (fourth_tail hg hr)
  have hs : meshPrimitive (d := d) (m+1) ⁻¹' endpointLarge m a ⊆ ⋃ b, E b := by
    rintro v ⟨b,hb⟩
    refine Set.mem_iUnion.mpr ⟨b,?_⟩
    rw [dist_eq_norm,grid_difference,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (Real.sqrt (m+1:ℕ))⁻¹)] at hb
    exact (le_inv_mul_iff₀ (by positivity : 0 < Real.sqrt (m+1:ℕ))).mp hb
  have he : (gridLaw G m : Measure (Fin (m+2) → VectorD d)).real (endpointLarge m a) =
      (packet G (m+1)).real (meshPrimitive (m+1) ⁻¹' endpointLarge m a) :=
    congrArg ENNReal.toReal (Measure.map_apply (meshPrimitive_continuous _).measurable
      (endpointLarge_closed m a).measurableSet)
  rw [he]
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le E).trans
    ((sum_le_sum (fun b _ ↦ hm b)).trans ?_))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have h4 : r^4 = (((m+1:ℕ):ℝ)^2) * a^4 := by
    unfold r
    rw [mul_pow,show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [h4,Nat.cast_succ]
  exact le_of_eq (by field_simp)

theorem WalkIID.factorial_tight (h : WalkIID X (P : Measure Ω))
    (hg : MatchingGaussian X (P : Measure Ω) id (G : Measure (VectorD d))) :
    MeshTight (fun n : ℕ ↦ pathLaw P X n.factorial) := by
  have hG : IsGaussian (G : Measure (VectorD d)) :=
    isGaussian_of_map_eq_gaussianReal (fun L ↦ ⟨0,_,(hg L).map_eq⟩)
  intro δ hδ ε hε
  let a := δ / 6
  have ha : 0 < a := by unfold a; positivity
  have he : 0 < ε/4 := by positivity
  have hu : Tendsto (fun m : ℕ ↦ (momentFour G / a^4) * (1/((m:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (momentFour G / a^4))
  obtain ⟨R,hR⟩ := exists_nat_gt (2 * traceVariance X (P : Measure Ω) / a^2)
  obtain ⟨m,hm,hm'⟩ := ((hu.eventually_lt_const he).and (eventually_ge_atTop R)).exists
  have hcut : 2 * traceVariance X (P : Measure Ω) ≤ ((m:ℝ)+1)*a^2 := by
    apply (div_le_iff₀ (by positivity : 0 < a^2)).mp
    have hle : (R:ℝ) ≤ m := Nat.cast_le.mpr hm'
    linarith only [hle,hR]
  have hb := (grid_tail hG ha m).trans hm.le
  have hh := eventual_closed_bound (h.factorial_grid_limit hg m) (endpointLarge_closed m a) he
  refine ⟨m,?_⟩
  filter_upwards [hh,eventually_ge_atTop (m+1)] with n hn hn'
  have heq : (m+1)*(n.factorial/(m+1)) = n.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (Nat.succ_pos m) hn')
  have hp : 0 < n.factorial/(m+1) := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle,mul_zero] at heq
    exact (Nat.factorial_pos n).ne heq
  have ht := h.mesh_oscillation hp ha hcut
  rw [heq,show 6*a = δ by unfold a; ring] at ht
  exact ht.trans (by linarith only [hb,hn])

#print axioms WalkIID.factorial_tight
end
end KiwiLean.P5d
