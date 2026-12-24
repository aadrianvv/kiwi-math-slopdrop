import KiwiLean.R400.RealSeamReflection
import KiwiLean.R400.UpperExtremal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BE §7: analyticity and omission of the reflected slit map

The normalized quadrilateral and modular data are explicitly supplied.
On the real seams, the chart meets three modular geodesics; their fixed
involutions make lambda real. Schwarz reflection then gives holomorphy
on the old slit and the regular reciprocal chart. No cusp limit, order,
covering group or source-disk witness is inferred from range alone.
-/

set_option autoImplicit false

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace KiwiLean.R400.ReflectedSlit

open UpperExtremal (PuncturedSlitData doubleSlit coveringParameter positiveMark
  positiveMark_coveringParameter)
open RealSeamReflection

def upperHalf : Set ℂ := {z | 0 < z.im}

private theorem isOpen_upperHalf : IsOpen upperHalf :=
  isOpen_lt continuous_const Complex.continuous_im

/-- The quadrilateral interior `G` of BE §7, not the smaller fundamental triangle. -/
def quadrilateral : Set ℂ := {z |
  0 < z.im ∧ 0 < z.re ∧ z.re < 2 ∧ 1/4 < Complex.normSq (z - 1/2)}

/-- The three open sides met by the slit rays, with all real vertices excluded. -/
def slitSide : Set ℂ := {z |
  0 < z.im ∧ (z.re = 0 ∨ z.re = 2 ∨ Complex.normSq (z - 1/2) = 1/4)}

def exteriorSlit : Set ℂ := {z | z.im ≠ 0 ∨ z.re < -1 ∨ 1 < z.re}

def exteriorAway (a : ℝ) : Set ℂ := exteriorSlit \ {-(a : ℂ)}

theorem isOpen_exteriorAway (a : ℝ) : IsOpen (exteriorAway a) :=
  ((isOpen_ne_fun Complex.continuous_im continuous_const).union
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re))).sdiff isClosed_singleton

theorem exteriorAway_conj (a : ℝ) : MapsTo conj (exteriorAway a) (exteriorAway a) := by
  intro z hz
  refine ⟨?_, ?_⟩
  · change (conj z).im ≠ 0 ∨ (conj z).re < -1 ∨ 1 < (conj z).re
    simpa only [Complex.conj_im, Complex.conj_re, neg_ne_zero] using
      (show z.im ≠ 0 ∨ z.re < -1 ∨ 1 < z.re from hz.1)
  · intro eq
    have h := congrArg conj (show conj z = -(a : ℂ) from eq)
    exact hz.2 (by simpa using h)

noncomputable def halfTurn (z : ℂ) : ℂ := -z⁻¹

theorem halfTurn_im (z : ℂ) : (halfTurn z).im = z.im / Complex.normSq z := by
  rw [halfTurn, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]

private theorem upper_ne_zero {z : ℂ} (hz : z ∈ upperHalf) : z ≠ 0 := by
  intro e
  change 0 < z.im at hz
  simp [e] at hz

theorem halfTurn_upper {z : ℂ} (hz : z ∈ upperHalf) : halfTurn z ∈ upperHalf := by
  change 0 < (halfTurn z).im
  rw [halfTurn_im]
  exact div_pos hz (Complex.normSq_pos.mpr (upper_ne_zero hz))

private theorem shiftTwo_upper {z : ℂ} (hz : z ∈ upperHalf) : z + 2 ∈ upperHalf := by
  change 0 < (z + 2).im
  have two_im : (2 : ℂ).im = 0 := rfl
  rwa [Complex.add_im, two_im, add_zero]

/-- The precise elementary modular laws used on the three slit sides.
No covering or numerical approximation is a field. -/
structure UpperModularData where
  value : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ value upperHalf
  omits : ∀ z ∈ upperHalf, value z ≠ 0 ∧ value z ≠ 1
  conjugates : ∀ z ∈ upperHalf, value (-conj z) = conj (value z)
  periodTwo : ∀ z ∈ upperHalf, value (z+2) = value z
  inversion : ∀ z ∈ upperHalf, value (halfTurn z) = 1 - value z

/-- Only the portions of BE's normalized conformal quadrilateral chart
needed here: analytic in the upper half-plane, the three boundary arcs,
and continuous up to their interiors. Existence is not assumed internally. -/
structure NormalizedQuadrilateral (a : ℝ) where
  chart : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ chart upperHalf
  mapsQuadrilateral : MapsTo chart upperHalf quadrilateral
  continuousAtSides : ContinuousOn chart (exteriorAway a ∩ {z | 0 ≤ z.im})
  mapsSides : ∀ z ∈ exteriorAway a, z.im = 0 → chart z ∈ slitSide

/-- On the round side, the reflection in the imaginary axis agrees
pointwise with the parabolic word `S T² S`. -/
theorem halfTurn_shift_halfTurn_on_circle {z : ℂ} (hz : z ∈ upperHalf)
    (circle : Complex.normSq (z-1/2) = 1/4) :
    halfTurn (halfTurn z + 2) = -conj z := by
  have zn := upper_ne_zero hz
  have shifted := upper_ne_zero (shiftTwo_upper (halfTurn_upper hz))
  have normEq : Complex.normSq z = z.re := by
    have hr : (1/2 : ℂ).re = 1/2 := by norm_num
    have hi : (1/2 : ℂ).im = 0 := by norm_num
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hr, hi, sub_zero] at circle ⊢
    nlinarith
  have addc : z + conj z = 2 * z * conj z := by
    rw [mul_assoc, Complex.mul_conj, normEq, Complex.add_conj]
    push_cast
    rfl
  have mult : (halfTurn z + 2) * conj z = 1 := by
    apply (mul_left_cancel₀ zn)
    calc
      z * ((halfTurn z + 2) * conj z) = ((-1 : ℂ) + 2*z) * conj z := by
        unfold halfTurn
        field_simp
      _ = z * 1 := by linear_combination -addc
  have eq : (halfTurn z + 2)⁻¹ = conj z := by
    apply mul_left_cancel₀ shifted
    rw [mul_inv_cancel₀ shifted, mult]
  change -(halfTurn z + 2)⁻¹ = -conj z
  rw [eq]

/-- Reality of lambda on exactly the three side arcs needed for BE §7. -/
theorem modular_real_on_slitSide (Λ : UpperModularData) {z : ℂ} (hz : z ∈ slitSide) :
    (Λ.value z).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have hu : z ∈ upperHalf := hz.1
  rw [← Λ.conjugates z hu]
  rcases hz.2 with reZero | reTwo | circle
  · congr 1
    apply Complex.ext <;> simp [reZero]
  · have hEq : (-conj z + 2) + 2 = z := by
      apply Complex.ext
      · simp [reTwo]
      · simp
    have hUp : -conj z ∈ upperHalf := by
      change 0 < (-conj z).im
      simpa using (show 0 < z.im from hu)
    calc
      _ = Λ.value ((-conj z + 2) + 2) :=
        ((Λ.periodTwo _ (shiftTwo_upper hUp)).trans (Λ.periodTwo _ hUp)).symm
      _ = Λ.value z := congrArg Λ.value hEq
  · rw [← halfTurn_shift_halfTurn_on_circle hu circle]
    rw [Λ.inversion _ (shiftTwo_upper (halfTurn_upper hu)), Λ.periodTwo _ (halfTurn_upper hu),
      Λ.inversion _ hu, sub_sub_cancel]

noncomputable def unreflected {a : ℝ} (Λ : UpperModularData) (φ : NormalizedQuadrilateral a) :
    ℂ → ℂ := Λ.value ∘ φ.chart

private theorem chart_maps_closedUpper {a : ℝ} (φ : NormalizedQuadrilateral a) :
    MapsTo φ.chart (exteriorAway a ∩ {z | 0 ≤ z.im}) upperHalf := by
  intro z hz
  rcases (show 0 ≤ z.im from hz.2).eq_or_lt with zero | pos
  · exact (φ.mapsSides z hz.1 zero.symm).1
  · exact (φ.mapsQuadrilateral pos).1

/-- The reflected exterior-slit map; raw values at the excluded cusp are immaterial. -/
noncomputable def exteriorMap {a : ℝ} (Λ : UpperModularData) (φ : NormalizedQuadrilateral a) :
    ℂ → ℂ := reflectReal (unreflected Λ φ)

theorem exteriorMap_analytic {a : ℝ} (Λ : UpperModularData) (φ : NormalizedQuadrilateral a) :
    AnalyticOnNhd ℂ (exteriorMap Λ φ) (exteriorAway a) := by
  apply analyticOnNhd_reflectReal (isOpen_exteriorAway a) (exteriorAway_conj a)
  · exact (Λ.analytic.continuousOn).comp φ.continuousAtSides (chart_maps_closedUpper φ)
  · intro z _ hz
    exact ((Λ.analytic _ (φ.mapsQuadrilateral hz).1).comp (φ.analytic z hz)).differentiableAt
  · intro z hz zero
    exact modular_real_on_slitSide Λ (φ.mapsSides z hz zero)

theorem exteriorMap_omits {a : ℝ} (Λ : UpperModularData) (φ : NormalizedQuadrilateral a)
    {z : ℂ} (hz : z ∈ exteriorAway a) :
    exteriorMap Λ φ z ≠ 0 ∧ exteriorMap Λ φ z ≠ 1 := by
  by_cases h : 0 ≤ z.im
  · rw [exteriorMap, reflectReal_eq_of_nonneg h]
    exact Λ.omits _ (chart_maps_closedUpper φ ⟨hz, h⟩)
  · have hn : z.im < 0 := lt_of_not_ge h
    have hpos : 0 ≤ (conj z).im := by simpa only [Complex.conj_im, neg_nonneg] using hn.le
    have ho := Λ.omits _ (chart_maps_closedUpper φ ⟨exteriorAway_conj a hz, hpos⟩)
    rw [exteriorMap, reflectReal_eq_of_neg hn]
    exact ⟨fun h => ho.1 (by simpa [unreflected] using congrArg conj h),
      fun h => ho.2 (by simpa [unreflected] using congrArg conj h)⟩

/-- In the reciprocal coordinate `u`, `halfTurn u` is the old slit
point `-1/u`. Both deleted points are handled explicitly. -/
theorem halfTurn_mem_exteriorAway {a : ℝ} {u : ℂ} (hu : u ∈ doubleSlit)
    (h₀ : u ≠ 0) (h₁ : u ≠ ((1/a : ℝ) : ℂ)) : halfTurn u ∈ exteriorAway a := by
  refine ⟨?_, ?_⟩
  · change (halfTurn u).im ≠ 0 ∨ (halfTurn u).re < -1 ∨ 1 < (halfTurn u).re
    rcases hu with nonreal | realInside
    · left
      rw [halfTurn_im]
      exact div_ne_zero nonreal (Complex.normSq_pos.mpr h₀).ne'
    · by_cases vim : u.im = 0
      · right
        have ure : u.re ≠ 0 := fun e => h₀ (Complex.ext e vim)
        have huReal : u = (u.re : ℂ) := Complex.ext rfl vim
        have hRe : (halfTurn u).re = -(u.re)⁻¹ := by
          calc
            _ = (halfTurn (u.re : ℂ)).re := congrArg (Complex.re ∘ halfTurn) huReal
            _ = _ := by
              have e : halfTurn (u.re : ℂ) = ((-(u.re)⁻¹ : ℝ) : ℂ) := by
                push_cast
                rfl
              rw [e, Complex.ofReal_re]
        have absOutside : 1 < |(halfTurn u).re| := by
          rw [hRe, abs_neg, abs_inv]
          exact (one_lt_inv₀ (abs_pos.mpr ure)).mpr (abs_lt.mpr realInside)
        by_contra! inside
        exact absOutside.not_ge (abs_le.mpr ⟨inside.1, inside.2⟩)
      · left
        rw [halfTurn_im]
        exact div_ne_zero vim (Complex.normSq_pos.mpr h₀).ne'
  · intro eq
    have h : halfTurn u = -(a : ℂ) := eq
    have i : u⁻¹ = (a : ℂ) := neg_injective h
    have orig := congrArg (fun z : ℂ => z⁻¹) i
    apply h₁
    simpa [one_div] using orig

/-- The normalized reflected profile in the regular source chart. -/
noncomputable def reciprocalMap {a : ℝ} (Λ : UpperModularData) (φ : NormalizedQuadrilateral a) :
    ℂ → ℂ := exteriorMap Λ φ ∘ halfTurn

theorem reciprocalMap_analytic_off_cusps {a : ℝ} (ha : 1 < a) (Λ : UpperModularData)
    (φ : NormalizedQuadrilateral a) {u : ℂ} (hu : u ∈ doubleSlit) (h₀ : u ≠ 0)
    (h₁ : u ≠ positiveMark (coveringParameter a)) :
    AnalyticAt ℂ (reciprocalMap Λ φ) u := by
  rw [positiveMark_coveringParameter ha] at h₁
  exact (exteriorMap_analytic Λ φ _ (halfTurn_mem_exteriorAway hu h₀ h₁)).comp
    ((analyticAt_id.inv h₀).neg)

theorem reciprocalMap_omits_off_cusps {a : ℝ} (ha : 1 < a) (Λ : UpperModularData)
    (φ : NormalizedQuadrilateral a) {u : ℂ} (hu : u ∈ doubleSlit) (h₀ : u ≠ 0)
    (h₁ : u ≠ positiveMark (coveringParameter a)) :
    reciprocalMap Λ φ u ≠ 0 ∧ reciprocalMap Λ φ u ≠ 1 := by
  rw [positiveMark_coveringParameter ha] at h₁
  exact exteriorMap_omits Λ φ (halfTurn_mem_exteriorAway hu h₀ h₁)

/-- The two local asymptotic inputs still needed after reflection and omission.
The actual functions in the limits are the ones constructed above. -/
structure CuspLimits {a : ℝ} (Λ : UpperModularData) (φ : NormalizedQuadrilateral a) where
  zeroCoeff : ℂ
  oneCoeff : ℂ
  zeroCoeff_ne : zeroCoeff ≠ 0
  oneCoeff_ne : oneCoeff ≠ 0
  zeroLimit : Tendsto (fun u => reciprocalMap Λ φ u / u^2) (𝓝[≠] (0 : ℂ)) (𝓝 zeroCoeff)
  oneLimit : Tendsto
    (fun u => (reciprocalMap Λ φ u - 1) / (u - positiveMark (coveringParameter a)))
    (𝓝[≠] (positiveMark (coveringParameter a))) (𝓝 oneCoeff)

/-- The `analytic_off` and `omits_off` fields are consequences of the
quadrilateral geometry, modular symmetries, and actual Schwarz reflection. -/
noncomputable def puncturedSlitData {a : ℝ} (ha : 1 < a) (Λ : UpperModularData)
    (φ : NormalizedQuadrilateral a) (D : CuspLimits Λ φ) :
    PuncturedSlitData (coveringParameter a) where
  raw := reciprocalMap Λ φ
  analytic_off := fun _ hu h₀ h₁ => reciprocalMap_analytic_off_cusps ha Λ φ hu h₀ h₁
  omits_off := fun _ hu h₀ h₁ => reciprocalMap_omits_off_cusps ha Λ φ hu h₀ h₁
  zeroCoeff := D.zeroCoeff
  oneCoeff := D.oneCoeff
  zeroCoeff_ne := D.zeroCoeff_ne
  oneCoeff_ne := D.oneCoeff_ne
  zeroLimit := D.zeroLimit
  oneLimit := D.oneLimit

end KiwiLean.R400.ReflectedSlit
