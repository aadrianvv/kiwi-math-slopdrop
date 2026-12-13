import KiwiLean.P6b.ReciprocalBasic
import KiwiLean.P6b.DeletionBranch

/-! P6b reciprocal boundary: the right secant derivative of the actual
P6a profile tends to -k/2. The affine extension on the left therefore
has a strict derivative, suitable for a moving-center deletion limit. -/
namespace KiwiLean.P6b.Reciprocal
open KiwiLean.P6a KiwiLean.P6b.Deletion Filter
open scoped Topology
noncomputable section

variable {H : ℝ → ℝ} {t : ℕ} {q : ℝ}

theorem large_pivot (t : ℕ) : largeMass t (pivot t) = pivot t := by
  rw [largeMass,massGap,mul_pivot,sub_self,zero_div,Real.sqrt_zero,add_zero,pivot]

theorem small_pivot (t : ℕ) : smallMass t (pivot t) = pivot t := by
  rw [smallMass,large_pivot]
  linarith only [mul_pivot t]

/-- At the point itself we fill in the removable secant singularity. -/
def trend (t : ℕ) (q : ℝ) :=
  if pivot t < q then entropySlope t q else -((t:ℝ)+1)/2

theorem trend_right (hq : pivot t < q) : trend t q = entropySlope t q := ite_eq_left hq

theorem trend_left (hq : q ≤ pivot t) : trend t q = -((t:ℝ)+1)/2 := ite_eq_right hq.not_gt

theorem trend_pivot (t : ℕ) : trend t (pivot t) = -((t:ℝ)+1)/2 := trend_left le_rfl

/-- Apply the real mean value theorem to log on the interval between
the two masses, before sending that interval to a singleton. -/
private theorem log_intermediate (ht : 1 ≤ t) (hl : pivot t < q) (hu : q < 1/(t:ℝ)) :
    ∃ x ∈ Set.Ioo (smallMass t q) (largeMass t q), entropySlope t q = -(x⁻¹)/2 := by
  obtain ⟨hb,hba,_⟩ := mass_equations ht hl hu
  have hc : ContinuousOn Real.log (Set.Icc (smallMass t q) (largeMass t q)) :=
    fun _ hx ↦ (Real.continuousAt_log (hb.trans_le hx.1).ne').continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope Real.log (fun x : ℝ ↦ x⁻¹) hba hc
    (fun _ hx ↦ Real.hasDerivAt_log (hb.trans hx.1).ne')
  have hs := slope_identity ht hl hu
  rw [← he] at hs
  exact ⟨x,hx,by linarith only [hs]⟩

theorem trend_continuous (ht : 1 ≤ t) : ContinuousAt (trend t) (pivot t) := by
  have ha : Continuous (largeMass t) := by unfold largeMass massGap; fun_prop
  have hb : Continuous (smallMass t) := by unfold smallMass largeMass massGap; fun_prop
  have hA := ha.tendsto (pivot t)
  have hB := hb.tendsto (pivot t)
  rw [large_pivot] at hA
  rw [small_pivot] at hB
  let F (x : ℝ) := -(x⁻¹)/2
  have hF : ContinuousAt F (pivot t) := by
    have hp := pivot_pos t
    unfold F
    fun_prop (disch := positivity)
  have he : F (pivot t) = trend t (pivot t) := by
    rw [trend_pivot]
    simp [F,pivot]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hF.tendsto ε hε)
  filter_upwards [(Metric.tendsto_nhds.mp hA) δ hδ,(Metric.tendsto_nhds.mp hB) δ hδ,
    gt_mem_nhds (pivot_upper ht)] with q hqa hqb hq
  rcases lt_or_ge (pivot t) q with hlt|hle
  · obtain ⟨x,hx,hs⟩ := log_intermediate ht hlt hq
    have hdist : dist x (pivot t) < δ := by
      rw [Real.dist_eq,abs_lt] at hqa hqb ⊢
      exact ⟨by linarith only [hqb.1,hx.1],by linarith only [hqa.2,hx.2]⟩
    rw [trend_right hlt,hs,← he]
    exact hd (Metric.mem_ball.mpr hdist)
  · rw [trend_left hle,trend_pivot,dist_self]
    exact hε

theorem right_slope_limit (ht : 1 ≤ t) :
    Tendsto (entropySlope t) (𝓝[>] (pivot t)) (𝓝 (-((t:ℝ)+1)/2)) := by
  rw [← trend_pivot t]
  refine ((trend_continuous ht).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact trend_right hq

/-- The right-hand difference quotient is an intermediate derivative
of H, while the left-hand quotient is exactly the affine slope. -/
theorem tangent_derivative (h : Scalar.Profile H) (ht : 1 ≤ t) :
    HasDerivAt (tangent t H) (trend t (pivot t)) (pivot t) := by
  refine hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨?_,?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hlt : q < pivot t := hq
    rw [slope_def_field,tangent_left H hlt,tangent_pivot,profile_pivot h t,trend_pivot]
    apply (eq_div_iff (sub_ne_zero.mpr hlt.ne)).mpr
    ring
  · refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
      (Metric.tendsto_nhds.mp (trend_continuous ht).tendsto ε hε)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (pivot t) hδ),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (pivot_upper ht))] with q hq hdist hupper
    have hlt : pivot t < q := hq
    have hq' : q < 1/(t:ℝ) := hupper
    have hmax : q ≤ 1 := hq'.le.trans
      ((div_le_one (Nat.cast_pos.mpr ht : 0 < (t:ℝ))).mpr (Nat.one_le_cast.mpr ht))
    have hc : ContinuousOn H (Set.Icc (pivot t) q) :=
      h.continuous.mono (fun _ hx ↦ ⟨(pivot_pos t).trans_le hx.1,hx.2.trans hmax⟩)
    obtain ⟨x,hx,hs⟩ := exists_hasDerivAt_eq_slope H (trend t) hlt hc
      (fun x hx ↦ by
        rw [trend_right hx.1]
        exact (profile_strict h ht hx.1 (hx.2.trans hq')).hasDerivAt)
    have hwithin : dist x (pivot t) < δ := by
      have hh := Metric.mem_ball.mp hdist
      rw [Real.dist_eq,abs_lt] at hh ⊢
      exact ⟨by linarith only [hδ,hx.1],by linarith only [hh.2,hx.2]⟩
    rw [slope_def_field,tangent_right H hlt.le,tangent_pivot,← hs]
    exact hd (Metric.mem_ball.mpr hwithin)

/-- Strict rather than ordinary differentiability permits the original
density and the deleted density to vary simultaneously. -/
theorem tangent_strict (h : Scalar.Profile H) (ht : 1 ≤ t) :
    HasStrictDerivAt (tangent t H) (-((t:ℝ)+1)/2) (pivot t) := by
  have he : ∀ᶠ q in 𝓝 (pivot t), HasDerivAt (tangent t H) (trend t q) q := by
    filter_upwards [gt_mem_nhds (pivot_upper ht)] with q hq
    rcases lt_trichotomy q (pivot t) with hlt|heq|hgt
    · have hlin : HasDerivAt
          (fun x : ℝ ↦ Real.log ((t:ℝ)+1) - ((t:ℝ)+1)/2 * (x-pivot t)) (trend t q) q := by
        rw [trend_left hlt.le]
        refine ((((hasDerivAt_id q).sub_const (pivot t)).const_mul (((t:ℝ)+1)/2)).const_sub
          (Real.log ((t:ℝ)+1))).congr_deriv ?_
        ring
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hlt] with x hx
      exact tangent_left H hx
    · subst q
      exact tangent_derivative h ht
    · rw [trend_right hgt]
      refine (profile_strict h ht hgt hq).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt] with x hx
      exact tangent_right H hx.le
  exact (hasStrictDerivAt_of_hasDerivAt_of_continuousAt he
    (trend_continuous ht)).congr_deriv (trend_pivot t)

#print axioms right_slope_limit
#print axioms tangent_derivative
#print axioms tangent_strict
end
end KiwiLean.P6b.Reciprocal
