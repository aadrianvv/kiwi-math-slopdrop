import KiwiLean.P5e.PriceBall
import KiwiLean.P5e.PriceSurvival

/-! The range of the exponent follows from the geometric price
condition alone. Compare with a positive dual coordinate on the unit
ball, then send the radius to zero. No eigenvalue comparison is used. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory Set Metric Filter KiwiLean.P5e.Squash Real
open scoped Topology
noncomputable section

variable {d : ℕ} [Nonempty (Fin d)] {K : Set (Space d)}
    {v : Space d} {f : Space d → ℝ} {p : ℝ}

theorem HarmonicPrice.range (h : HarmonicPrice K v p f)
    (hk : Pointed K) (hv : v ∈ K) : 0 < p ∧ p ≤ 1 := by
  have h₀ : f 0 = 0 := le_antisymm (le_of_not_gt (fun hf ↦
    (h.positive _).mpr hf hk.zero)) (h.nonneg _)
  have hn : v ≠ 0 := by
    intro he
    have hu := h.normalized
    rw [he,neg_zero,h₀] at hu
    exact zero_ne_one hu
  obtain ⟨L,hL⟩ := hk.positive
  have hLv := hL _ hv hn
  let H := sphere (0 : Space d) 1 ∩ {z | L z ≤ 0}
  have hh : IsCompact H := (isCompact_sphere _ _).inter_right
    (isClosed_le L.continuous continuous_const)
  have hm : ∃ m > 0, ∀ z ∈ H, m ≤ f z := by
    rcases H.eq_empty_or_nonempty with he|he
    · exact ⟨1,one_pos,by simp [he]⟩
    obtain ⟨z,hz,hmin⟩ := hh.exists_isMinOn he h.cont.continuousOn
    have hz' : z ≠ 0 := by
      intro hx
      have hh' := mem_sphere_zero_iff_norm.mp hz.1
      simp [hx] at hh'
    have hzK : z ∉ K := fun h' ↦ (hL _ h' hz').not_ge hz.2
    exact ⟨f z,(h.positive _).mp hzK,fun _ hu ↦ hmin hu⟩
  obtain ⟨m,hm,hmin⟩ := hm
  let c := m/(‖L‖+1)
  have hc : 0 < c := by unfold c; positivity
  have hb : ∀ z ∈ sphere (0 : Space d) 1, 0 ≤ f z + (c • L) z := by
    intro z hz
    rw [_root_.smul_apply,smul_eq_mul]
    by_cases hw : 0 ≤ L z
    · exact add_nonneg (h.nonneg _) (mul_nonneg hc.le hw)
    have hu := L.le_opNorm z
    rw [mem_sphere_zero_iff_norm.mp hz,mul_one,Real.norm_eq_abs] at hu
    have hh' : -L z ≤ ‖L‖+1 :=
      ((neg_le_abs _).trans hu).trans (le_add_of_nonneg_right zero_le_one)
    have he : c*(‖L‖+1) = m := div_mul_cancel₀ _ (by positivity)
    linarith only [hmin z ⟨hz,le_of_not_ge hw⟩,he,mul_le_mul_of_nonneg_left hh' hc.le]
  have hg : ∀ z ∈ K, 0 ≤ f z + (c • L) z := by
    intro z hz
    rw [_root_.smul_apply,smul_eq_mul]
    by_cases he : z = 0
    · simp [he,h₀]
    exact add_nonneg (h.nonneg _) (mul_nonneg hc.le (hL z hz he).le)
  have hf : Tendsto (fun r : ℝ ↦ f (r • -v)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Continuous (fun r : ℝ ↦ f (r • -v)) :=
      h.cont.comp (continuous_id.smul continuous_const)
    simpa only [zero_smul,h₀] using (ht.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  constructor
  · by_contra! hnp
    have h' : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 ∧ f (r • -v) < 1 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),hf.eventually
          (gt_mem_nhds zero_lt_one)] with r hr h₁ h₂
      exact ⟨hr,h₁,h₂⟩
    obtain ⟨r,hr,hr',hh'⟩ := h'.exists
    have hu := rpow_le_rpow_of_exponent_ge (show 0 < r from hr) hr'.le hnp
    rw [rpow_zero] at hu
    rw [h.homogeneous r hr,h.normalized,mul_one] at hh'
    exact hh'.not_ge hu
  · by_contra! hgt
    have hp : 0 < p-1 := sub_pos.mpr hgt
    have hh' : Tendsto (fun r : ℝ ↦ r^(p-1)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_rpow hp.ne'] using ((Real.continuous_rpow_const hp.le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have hh'' : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1/‖v‖ ∧ r^(p-1) < c*L v := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by positivity : 0 < 1/‖v‖)),hh'.eventually
          (gt_mem_nhds (mul_pos hc hLv))] with r hr h₁ h₂
      exact ⟨hr,h₁,h₂⟩
    obtain ⟨r,hr,h₁,h₂⟩ := hh''.exists
    have hx : r • -v ∈ closedBall (0 : Space d) 1 := by
      rw [mem_closedBall,dist_zero_right,norm_smul,norm_neg,Real.norm_of_nonneg hr.le]
      exact ((lt_div_iff₀ (norm_pos_iff.mpr hn)).mp h₁).le
    have hy := h.mean.ball h.cont hk.closed (c • L) hb hg _ hx
    rw [h.homogeneous r hr,h.normalized,mul_one,_root_.smul_apply,
      map_smul,map_neg,smul_eq_mul,smul_eq_mul] at hy
    rw [rpow_sub hr,rpow_one,div_lt_iff₀ hr] at h₂
    linarith only [hy,h₂]

#print axioms HarmonicPrice.range
end
end KiwiLean.P5e.Cone.Mesh
