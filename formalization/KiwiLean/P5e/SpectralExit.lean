import KiwiLean.P5e.SpectralRotation
import KiwiLean.P5e.ConeNormalCap

/-! A standard path hits every fixed centered sphere in finite time.
Only a single deterministic Gaussian marginal and continuity are needed. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory ProbabilityTheory Filter Set Metric KiwiLean.P5d RestartD
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ}

abbrev brown (d : ℕ) := Law (standard d)

def shell (d : ℕ) (r : ℝ) : Set (VectorD d) := {y | ‖toEuclidean d y‖ = r}

theorem shell_closed (d : ℕ) (r : ℝ) : IsClosed (shell d r) :=
  isClosed_eq (toEuclidean d).continuous.norm continuous_const

def radius (d : ℕ) (r : ℝ) := hit (shell d r)

theorem radius_stop (d : ℕ) (r : ℝ) : Stop (radius d r) :=
  hit_stop (shell_closed d r)

theorem norm_before {r : ℝ} (hr : 0 < r) {x : Path d} (hx : x 0 = 0)
    {t : ℝ≥0} (ht : (t:ℝ≥0∞) < radius d r x) : ‖toEuclidean d (x t)‖ < r := by
  by_contra! h
  have hc : Continuous (fun s : ℝ≥0 ↦ ‖toEuclidean d (x s)‖) :=
    ((toEuclidean d).continuous.comp x.continuous).norm
  obtain ⟨s,hs,hh⟩ := intermediate_value_Icc (show (0:ℝ≥0) ≤ t from bot_le) hc.continuousOn
    (show r ∈ Icc ‖toEuclidean d (x 0)‖ ‖toEuclidean d (x t)‖ by
      rw [hx,map_zero,norm_zero]; exact ⟨hr.le,h⟩)
  exact ht.not_ge ((hit_le (F := shell d r) (x := x) (t := s) hh).trans
    (ENNReal.coe_le_coe.mpr hs.2))

theorem project_normal {t : ℝ} (ht : 0 < t) :
    (brown d).map (fun x ↦ (Real.sqrt t)⁻¹ • project (toEuclidean d) t x) =
      stdGaussian (Euclid d) := by
  have he := project_law (wiener_spec (1 : Matrix (Fin d) (Fin d) ℝ)) (toEuclidean d) ht
  rw [endpoint_euclidean,multivariateGaussian_zero_one] at he
  exact he

theorem finite [Nonempty (Fin d)] {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂brown d, radius d r x ≠ ∞ := by
  rw [ae_iff]
  let A := {x : Path d | ¬ radius d r x ≠ ∞}
  by_contra hz
  have hh : stdGaussian (Euclid d) {0} < brown d A :=
    lt_of_le_of_lt ((standard_density (Fin d) _).trans_eq (measure_singleton _))
      (pos_iff_ne_zero.mpr hz)
  obtain ⟨U,hU,ho,hle⟩ := Set.exists_isOpen_lt_of_lt _ _ hh
  obtain ⟨δ,hd,hδ⟩ := Metric.isOpen_iff.mp ho 0 (hU (mem_singleton _))
  let t := (r/δ)^2
  have ht : 0 < t := by unfold t; positivity
  have hm : Measurable (fun x ↦ (Real.sqrt t)⁻¹ • project (toEuclidean d) t x) :=
    (project_meas (toEuclidean d) t).const_smul (Real.sqrt t)⁻¹
  rw [← project_normal ht,Measure.map_apply hm ho.measurableSet] at hle
  apply hle.not_ge
  refine measure_mono_ae ?_
  filter_upwards [starts (standard d)] with x hx
  intro ha
  have he : radius d r x = ∞ := not_not.mp ha
  have hb := norm_before hr hx (t := t.toNNReal) (by rw [he]; exact ENNReal.coe_lt_top)
  apply hδ
  change (Real.sqrt t)⁻¹ • project (toEuclidean d) t x ∈ ball (0:Euclid d) δ
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_lt_iff₀ (show 0 < Real.sqrt t by positivity),show Real.sqrt t = r/δ from Real.sqrt_sq (by positivity),
    div_mul_cancel₀ _ hd.ne']
  exact hb

theorem radius_post (T : Rot d) (r : ℝ) (x : Path d) :
    radius d r (post T x) = radius d r x := by
  have he (t : ℝ≥0) : post T x t ∈ shell d r ↔ x t ∈ shell d r := by
    change ‖toEuclidean d (lift T (x t))‖ = r ↔ _
    rw [lift_apply,T.norm_map]
    rfl
  simp only [radius,hit,he]

#print axioms finite
#print axioms radius_post
end
end KiwiLean.P5e.Cone.Caps
