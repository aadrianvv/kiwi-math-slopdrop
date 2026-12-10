import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise

noncomputable section
namespace KiwiLean.Wave1_1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : Set E} {h : ℝ} {a : E}

/-- The geometric pyramid, expressed in coordinates with base height zero. -/
def pyramid (B : Set E) (h : ℝ) (a : E) : Set (ℝ × E) :=
  convexHull ℝ (insert (h, a) (Prod.mk 0 '' B))

theorem mem_pyramid_iff (hB : Convex ℝ B) (hn : B.Nonempty) (hh : 0 < h)
    (t : ℝ) (y : E) :
    (t,y) ∈ pyramid B h a ↔ t ∈ Icc 0 h ∧ y ∈ (t/h) • a +ᵥ ((1-t/h) • B) := by
  have hc : Convex ℝ (Prod.mk (0:ℝ) '' B) := by
    let f : E →ₗ[ℝ] ℝ × E := (0 : E →ₗ[ℝ] ℝ).prod LinearMap.id
    exact hB.linear_image f
  rw [pyramid, convexHull_insert (hn.image _), hc.convexHull_eq, convexJoin_singleton_left]
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, u, v, hu, hv, huv, hp⟩
    have H1 := congrArg Prod.fst hp
    have H2 := congrArg Prod.snd hp
    change u * h + v * 0 = t at H1
    change u • a + v • z = y at H2
    have ht : t/h = u := (div_eq_iff hh.ne').mpr (by linarith)
    refine ⟨⟨by nlinarith, by nlinarith [mul_nonneg hv hh.le]⟩, ?_⟩
    rw [ht, show 1 - u = v by linarith]
    exact ⟨v • z, smul_mem_smul_set hz, H2⟩
  · rintro ⟨⟨ht₀, hth⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨(0,z), ⟨z,hz,rfl⟩, t/h, 1-t/h, div_nonneg ht₀ hh.le, ?_, by ring, ?_⟩
    · exact sub_nonneg.mpr ((div_le_iff₀ hh).mpr (by simpa using hth))
    · apply Prod.ext
      · change t/h*h + (1-t/h)*0 = t
        field_simp
        ring
      · rfl

theorem isCompact_pyramid (hB : Convex ℝ B) (hn : B.Nonempty) (hBc : IsCompact B)
    (hh : 0 < h) : IsCompact (pyramid B h a) := by
  have eq : pyramid B h a =
      (fun p : ℝ × E => (p.1, (p.1/h) • a + (1-p.1/h) • p.2)) '' (Icc 0 h ×ˢ B) := by
    ext ⟨t,y⟩
    rw [mem_pyramid_iff hB hn hh]
    constructor
    · rintro ⟨ht, _, ⟨z,hz,rfl⟩,rfl⟩
      exact ⟨(t,z), ⟨ht,hz⟩, rfl⟩
    · rintro ⟨⟨r,z⟩, ⟨hr,hz⟩, e⟩
      cases e
      exact ⟨hr, _, smul_mem_smul_set hz, rfl⟩
  rw [eq]
  exact (isCompact_Icc.prod hBc).image (by fun_prop)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Cavalieri's pyramid formula for an arbitrary compact convex base in an adapted
coordinate chart. The apex need not be a lattice point. -/
theorem pyramid_volume (hB : Convex ℝ B) (hn : B.Nonempty) (hBc : IsCompact B)
    (hh : 0 < h) :
    (volume.prod μ) (pyramid B h a) =
      ENNReal.ofReal (h / (Module.finrank ℝ E + 1)) * μ B := by
  let d := Module.finrank ℝ E
  let f : ℝ → ℝ := fun t => (1-t/h)^d
  have slice (t : ℝ) :
      Prod.mk t ⁻¹' pyramid B h a =
      if t ∈ Icc 0 h then (t/h) • a +ᵥ ((1-t/h) • B) else ∅ := by
    ext y
    by_cases ht : t ∈ Icc 0 h
    · simp [mem_pyramid_iff hB hn hh, ht]
    · simp [mem_pyramid_iff hB hn hh, ht]
  rw [Measure.prod_apply (isCompact_pyramid hB hn hBc hh).isClosed.measurableSet]
  have eval (t : ℝ) : μ (Prod.mk t ⁻¹' pyramid B h a) =
      (Icc 0 h).indicator (fun t => ENNReal.ofReal (f t) * μ B) t := by
    rw [slice t]
    by_cases ht : t ∈ Icc 0 h
    · simp only [Set.indicator_of_mem ht, ite_eq_left ht]
      rw [measure_vadd, Measure.addHaar_smul_of_nonneg μ]
      exact sub_nonneg.mpr ((div_le_iff₀ hh).mpr (by simpa using ht.2))
    · simp only [Set.indicator_of_notMem ht, ite_eq_right ht, measure_empty]
  simp_rw [eval]
  rw [lintegral_indicator measurableSet_Icc,
    lintegral_mul_const _ (by fun_prop : Measurable (fun t => ENNReal.ofReal (f t)))]
  congr 1
  have hfcont : Continuous f := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hfcont.integrableOn_Icc]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]
    congr 1
    have H (t : ℝ) : f t = ((h-t)/h)^d := by
      dsimp [f]
      congr 1
      field_simp
    simp_rw [H]
    rw [show (∫ x in (0:ℝ)..h, ((h-x)/h)^d) =
        (∫ x in h-h..h-0, (x/h)^d) from
        intervalIntegral.integral_comp_sub_left (fun t : ℝ => (t/h)^d) h]
    simp only [sub_self, sub_zero, div_eq_mul_inv]
    rw [intervalIntegral.integral_comp_mul_right (fun t : ℝ => t^d) (inv_ne_zero hh.ne')]
    simp [hh.ne', integral_pow, d]
  · apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht
    dsimp [f]
    exact pow_nonneg (sub_nonneg.mpr ((div_le_iff₀ hh).mpr (by simpa using ht.2))) _

#print axioms pyramid_volume
#print axioms mem_pyramid_iff
#print axioms isCompact_pyramid
end KiwiLean.Wave1_1

