import KiwiLean.R403RieszDiagonal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A two-valued perturbation off the resonant lattice

To lift a basis from Σ to Σ + [0,v] one needs the difference multipliers
exp(i⟪t,v⟫) − 1 to be bounded away from zero. A general perturbation
theorem is unnecessary: shift just the near-resonant frequencies by
the same small u. The change to synthesis is the composition of a
coordinate projection, the original synthesis, and multiplication by
exp(i⟪u,x⟫) − 1. Invertibility is open in the operator norm.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal lp Classical Topology

noncomputable section
namespace KiwiLean.R403.Riesz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem wave_norm (t x : E) : ‖rieszWave t x‖ = 1 := by simp [rieszWave]

theorem wave_add_right (t x y : E) : rieszWave t (x+y) = rieszWave t x * rieszWave t y := by
  simp [rieszWave, inner_add_right, add_mul, Complex.exp_add]

theorem wave_add_left (t u x : E) : rieszWave (t+u) x = rieszWave t x * rieszWave u x := by
  simp [rieszWave, inner_add_left, add_mul, Complex.exp_add]

theorem wave_minus_le (t x : E) : ‖rieszWave t x - 1‖ ≤ ‖t‖ * ‖x‖ := by
  unfold rieszWave
  rw [mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (norm_inner_le_norm t x)

private theorem small_shift {v : E} (hv : v ≠ 0) {B A ε : ℝ} (he : 0 < ε) :
    ∃ u : E, ‖u‖ * B * A < ε ∧ 0 < ‖rieszWave u v - 1‖ := by
  have ht : Tendsto (fun s : ℝ => s • v) (𝓝[>] 0) (𝓝 (0:E)) := by
    have hc : Continuous (fun s : ℝ => s • v) := continuous_id.smul continuous_const
    simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖s • v‖ * B * A < ε :=
    ((ht.norm.mul_const B).mul_const A).eventually (gt_mem_nhds (by simpa using he))
  have hl : ∀ᶠ s in 𝓝[>] (0:ℝ), inner ℝ (s • v) v / 2 < Real.pi :=
    ((ht.inner tendsto_const_nhds).div_const 2).eventually
      (gt_mem_nhds (by simpa using Real.pi_pos))
  obtain ⟨s, ⟨hs', hl'⟩, hpos⟩ := ((hs.and hl).and
    (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioi 0)).exists
  refine ⟨s • v, hs', ?_⟩
  have hp : 0 < inner ℝ (s • v) v / 2 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact half_pos (mul_pos hpos (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  unfold rieszWave
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
  simpa using mul_pos (show (0:ℝ) < 2 by norm_num) (abs_pos.mpr
    (Real.sin_pos_of_pos_of_lt_pi hp hl').ne')

/-- Either the old phase or the shifted phase is bounded away from one. -/
private theorem away (u v t : E) :
    ‖rieszWave u v - 1‖ / 2 ≤ ‖rieszWave t v - 1‖ ∨
    ‖rieszWave u v - 1‖ / 2 ≤ ‖rieszWave (u+t) v - 1‖ := by
  have h : ‖rieszWave u v - 1‖ ≤ ‖rieszWave (u+t) v - 1‖ + ‖rieszWave t v - 1‖ := by
    rw [show ‖rieszWave u v - 1‖ = ‖(rieszWave u v - 1) * rieszWave t v‖ by
      rw [norm_mul, wave_norm, mul_one]]
    rw [wave_add_left]
    simpa only [sub_mul, one_mul, sub_sub_sub_cancel_right]
      using norm_sub_le (rieszWave u v * rieszWave t v - 1) (rieszWave t v - 1)
  by_cases h' : ‖rieszWave u v - 1‖ / 2 ≤ ‖rieszWave t v - 1‖
  · exact Or.inl h'
  · exact Or.inr (by linarith)

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {K : Set E} {ι : Type*}

/-- Keep all old frequencies except those close to the resonance lattice. -/
theorem perturb_off_lattice (hK : IsCompact K) {v : E} (hv : v ≠ 0)
    {t : ι → E} {S : ℓ²(ι, ℂ) ≃L[ℂ] Lp ℂ 2 (μ.restrict K)}
    (hS : Synthesizes S.toContinuousLinearMap t) :
    ∃ (s : ι → E) (U : ℓ²(ι, ℂ) ≃L[ℂ] Lp ℂ 2 (μ.restrict K)) (δ : ℝ),
      Synthesizes U.toContinuousLinearMap s ∧ 0 < δ ∧
        ∀ i, δ ≤ ‖rieszWave (s i) v - 1‖ := by
  let T := S.toContinuousLinearMap
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp S.nhds
  obtain ⟨b, hb'⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  obtain ⟨u, hsmall, hu⟩ := small_shift (B := B) (A := ‖T‖) hv hε
  let δ := ‖rieszWave u v - 1‖ / 2
  let good := fun i => δ ≤ ‖rieszWave (t i) v - 1‖
  let s := fun i => if good i then t i else u + t i
  let a := fun i => if good i then (0:ℂ) else 1
  have ha : ∀ i, ‖a i‖ ≤ 1 := by intro i; unfold a; split <;> simp
  let P := diag zero_le_one ha
  have hP : ‖P‖ ≤ 1 := norm_diag_le zero_le_one ha
  let w := fun x => rieszWave u x - 1
  have hw : AEStronglyMeasurable w (μ.restrict K) :=
    (show Continuous w by unfold w rieszWave; fun_prop).aestronglyMeasurable
  have hc : ∀ᵐ x ∂μ.restrict K, ‖w x‖ ≤ ‖u‖ * B := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (wave_minus_le u x).trans (mul_le_mul_of_nonneg_left
      ((hb' x hx).trans (le_max_left _ _)) (norm_nonneg _))
  let M := multiply hw hc
  have hM : ‖M‖ ≤ ‖u‖ * B := norm_multiply_le hw hc (mul_nonneg (norm_nonneg _) hB)
  have he : T + M.comp (T.comp P) ∈ Metric.ball T ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    apply lt_of_le_of_lt _ hsmall
    calc
      _ ≤ ‖M‖ * ‖T.comp P‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖u‖ * B) * (‖T‖ * 1) := mul_le_mul hM
        ((T.opNorm_comp_le P).trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _)))
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) hB)
      _ = _ := by rw [mul_one]
  obtain ⟨U, hU⟩ := hb he
  refine ⟨s, U, δ, ?_, half_pos hu, ?_⟩
  · intro i
    rw [hU, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, show P (impulse i) = a i • impulse i from diag_impulse _ _ i,
      map_smul, map_smul]
    filter_upwards [Lp.coeFn_add (T (impulse i)) (a i • M (T (impulse i))),
      Lp.coeFn_smul (a i) (M (T (impulse i))), multiply_coe hw hc (T (impulse i)),
      hS i] with x h₁ h₂ h₃ h₄
    change T (impulse i) x = rieszWave (t i) x at h₄
    change M (T (impulse i)) x = w x * T (impulse i) x at h₃
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄]
    by_cases h : good i
    · simp [s, a, h]
    · simp only [s, a, h, ↓reduceIte, one_mul, w, wave_add_left, sub_mul, add_sub_cancel]
  · intro i
    dsimp only [s]
    split
    · exact ‹good i›
    · exact (away u v (t i)).resolve_left ‹¬good i›

end KiwiLean.R403.Riesz

