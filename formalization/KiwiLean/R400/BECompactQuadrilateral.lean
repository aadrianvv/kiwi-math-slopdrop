import KiwiLean.R400.BECuspRates
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field

/-!
# BE §7: the actual quadrilateral and its compact boundary data

The quadrilateral is the strict epigraph of a single continuous height.
Vertical translation makes its simple connectivity literal. In the bounded
reciprocal target coordinate, the usual boundary values at infinity and zero
imply the two height limits needed by the independently proved cusp rates.
No existence of a boundary-extended conformal chart is asserted here.
-/

namespace KiwiLean.R400.BECompactQuadrilateral

open Complex Set Filter
open scoped Topology
open ReflectedSlit BECuspCharts BECuspRates UpperExtremal

noncomputable section

/-- On the strip the circular edge and the flat edge are one epigraph. -/
def lowerHeight (x : ℝ) : ℝ := Real.sqrt (x - x ^ 2)

private theorem circleCoordinate (z : ℂ) :
    Complex.normSq (z - 1/2) - 1/4 = Complex.normSq z - z.re := by
  have halfRe : (1/2 : ℂ).re = 1/2 := by norm_num
  have halfIm : (1/2 : ℂ).im = 0 := by norm_num
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, halfRe, halfIm]
  ring

theorem mem_quadrilateral_iff_epigraph (z : ℂ) :
    z ∈ quadrilateral ↔ 0 < z.re ∧ z.re < 2 ∧ lowerHeight z.re < z.im := by
  change (0 < z.im ∧ 0 < z.re ∧ z.re < 2 ∧ 1/4 < Complex.normSq (z-1/2)) ↔ _
  have circle : 1/4 < Complex.normSq (z-1/2) ↔ z.re - z.re ^ 2 < z.im ^ 2 := by
    have eq := circleCoordinate z
    have norm : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.normSq_apply]
      ring
    rw [norm] at eq
    constructor <;> intro h <;> linarith only [eq, h]
  rw [circle]
  constructor
  · rintro ⟨above, left, right, side⟩
    exact ⟨left, right, (Real.sqrt_lt' above).2 side⟩
  · rintro ⟨left, right, above⟩
    have imPos := (Real.sqrt_nonneg (z.re - z.re ^ 2)).trans_lt above
    exact ⟨imPos, left, right, (Real.sqrt_lt' imPos).1 above⟩

private def rise (z : ℂ) : ℂ := (lowerHeight z.re : ℂ) * I

private theorem rise_re (z : ℂ) : (rise z).re = 0 := by simp [rise, Complex.mul_re]

private theorem rise_im (z : ℂ) : (rise z).im = lowerHeight z.re := by
  simp [rise, Complex.mul_im]

private theorem continuous_rise : Continuous rise :=
  (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (Complex.continuous_re.sub (Complex.continuous_re.pow 2)))).mul continuous_const

/-- A plane homeomorphism whose restriction flattens the actual BE domain. -/
def flatten : ℂ ≃ₜ ℂ where
  toFun z := z - rise z
  invFun z := z + rise z
  left_inv z := by
    have h : (z - rise z).re = z.re := by simp [rise_re]
    change z - rise z + rise (z-rise z) = z
    have er : rise (z - rise z) = rise z := by
      change (lowerHeight (z - rise z).re : ℂ) * I = (lowerHeight z.re : ℂ) * I
      rw [h]
    rw [er, sub_add_cancel]
  right_inv z := by
    have h : (z + rise z).re = z.re := by simp [rise_re]
    change z + rise z - rise (z+rise z) = z
    have er : rise (z + rise z) = rise z := by
      change (lowerHeight (z + rise z).re : ℂ) * I = (lowerHeight z.re : ℂ) * I
      rw [h]
    rw [er, add_sub_cancel_right]
  continuous_toFun := continuous_id.sub continuous_rise
  continuous_invFun := continuous_id.add continuous_rise

/-- The convex half-strip remaining after the epigraph is flattened. -/
def halfStrip : Set ℂ := {z | 0 < z.re ∧ z.re < 2 ∧ 0 < z.im}

theorem quadrilateral_eq_flatten_preimage : quadrilateral = flatten ⁻¹' halfStrip := by
  ext z
  rw [mem_quadrilateral_iff_epigraph]
  change _ ↔ (0 < (z-rise z).re ∧ (z-rise z).re < 2 ∧ 0 < (z-rise z).im)
  simp only [Complex.sub_re, Complex.sub_im, rise_re, rise_im, sub_zero, sub_pos]

theorem quadrilateral_isOpen : IsOpen quadrilateral := by
  rw [quadrilateral_eq_flatten_preimage]
  apply flatten.continuous.isOpen_preimage
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im))

theorem quadrilateral_isSimplyConnected : IsSimplyConnected quadrilateral := by
  rw [quadrilateral_eq_flatten_preimage, flatten.isSimplyConnected_preimage]
  have convex : Convex ℝ halfStrip := (convex_halfSpace_re_gt 0).inter
    ((convex_halfSpace_re_lt 2).inter (convex_halfSpace_im_gt 0))
  have nonempty : halfStrip.Nonempty := ⟨1 + I, by norm_num [halfStrip]⟩
  let : ContractibleSpace halfStrip := convex.contractibleSpace nonempty
  exact inferInstanceAs (SimplyConnectedSpace halfStrip)

theorem quadrilateral_ne_univ : quadrilateral ≠ univ := by
  intro h
  have zero : (0 : ℂ) ∈ quadrilateral := h ▸ mem_univ 0
  exact (lt_irrefl (0 : ℝ)) zero.1

/-- These are the two uniform real-part bounds that turn ordinary
boundary convergence into the required cusp-height convergence. -/
theorem sideOrInterior_bounds {z : ℂ} (hz : z ∈ quadrilateral ∨ z ∈ slitSide) :
    0 < z.im ∧ 0 ≤ z.re ∧ z.re ≤ 2 ∧ z.re ≤ Complex.normSq z := by
  rcases hz with ⟨im, left, right, h⟩ | ⟨im, h | h | h⟩
  · have eq := circleCoordinate z
    exact ⟨im, left.le, right.le, by linarith only [eq, h]⟩
  · exact ⟨im, h.ge, by linarith only [h], h ▸ Complex.normSq_nonneg z⟩
  · have hz2 : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.normSq_apply]
      ring
    exact ⟨im, by linarith only [h], h.le, by nlinarith only [hz2, h, sq_nonneg z.im]⟩
  · have eq := circleCoordinate z
    have matchRe : Complex.normSq z = z.re := by linarith only [eq, h]
    have left : 0 ≤ z.re := matchRe ▸ Complex.normSq_nonneg z
    have reSq : z.re ^ 2 ≤ z.re := by
      rw [Complex.normSq_apply] at matchRe
      nlinarith only [matchRe, sq_nonneg z.im]
    have right : z.re ≤ 2 := by
      by_contra! beyond
      nlinarith only [reSq, mul_pos (show 0 < z.re by linarith only [beyond])
        (show 0 < z.re - 1 by linarith only [beyond])]
    exact ⟨im, left, right, matchRe.ge⟩

private theorem oldImage_lands {a : ℝ} (φ : NormalizedQuadrilateral a) {u : ℂ}
    (inside : u ∈ doubleSlit) (above : 0 ≤ u.im)
    (nz : u ≠ 0) (np : u ≠ finiteMark a) :
    oldImage φ u ∈ quadrilateral ∨ oldImage φ u ∈ slitSide := by
  rcases above.eq_or_lt with real | pos
  · right
    exact φ.mapsSides _ (halfTurn_mem_exteriorAway inside nz np) (by rw [halfTurn_im, ← real, zero_div])
  · exact Or.inl (φ.mapsQuadrilateral (halfTurn_upper pos))

/-- The reciprocal compactification sends the upper half-plane to a
bounded disk; in its closure, the infinity end has coordinate zero. -/
def compactify (z : ℂ) : ℂ := (z + I)⁻¹

theorem norm_compactify_lt_one {z : ℂ} (above : 0 < z.im) :
    ‖compactify z‖ < 1 := by
  have lower : 1 < ‖z+I‖ := by
    have hp := Complex.abs_im_le_norm (z+I)
    rw [Complex.add_im, Complex.I_im, abs_of_pos (by linarith only [above])] at hp
    exact (by linarith only [above] : 1 < z.im + 1).trans_le hp
  rw [compactify, norm_inv]
  exact (inv_lt_one₀ (zero_lt_one.trans lower)).2 lower

/-- Only ordinary values of the compactified conformal boundary chart
are retained. The large-height inputs are derived below, not included. -/
structure CompactBoundaryData {a : ℝ} (φ : NormalizedQuadrilateral a) : Prop where
  leftSide : ∀ x : ℝ, x < -a → (φ.chart (x : ℂ)).re = 0
  rightSide : ∀ x : ℝ, 1 < x → (φ.chart (x : ℂ)).re = 2
  roundSide : ∀ x : ℝ, -a < x → x < -1 →
    Complex.normSq (φ.chart (x : ℂ) - 1/2) = 1/4
  infinityCompact : Tendsto (fun u => compactify (oldImage φ u))
    (𝓝[upperPuncture 0] 0) (𝓝 0)
  finiteCompact : Tendsto (fun u => compactify (oldImage φ u))
    (𝓝[upperPuncture (finiteMark a)] (finiteMark a)) (𝓝 ((I : ℂ)⁻¹))

/-- Ordinary continuous boundary extension of the compactified chart
supplies both point limits. Chart values at the two punctures themselves
are deliberately irrelevant. -/
theorem compactBoundary_of_continuous_extension {a : ℝ} (ha : 1 < a)
    {φ : NormalizedQuadrilateral a} {extension : ℂ → ℂ}
    (continuous : ContinuousOn extension closedUpper)
    (onChart : ∀ u ∈ closedUpper, u ≠ 0 → u ≠ finiteMark a →
      extension u = compactify (oldImage φ u))
    (atZero : extension 0 = 0) (atFinite : extension (finiteMark a) = (I : ℂ)⁻¹)
    (left : ∀ x : ℝ, x < -a → (φ.chart (x : ℂ)).re = 0)
    (right : ∀ x : ℝ, 1 < x → (φ.chart (x : ℂ)).re = 2)
    (round : ∀ x : ℝ, -a < x → x < -1 →
      Complex.normSq (φ.chart (x : ℂ) - 1/2) = 1/4) :
    CompactBoundaryData φ := by
  have marksNe : finiteMark a ≠ 0 := by
    have positive : 0 < (1/a : ℝ) := div_pos zero_lt_one (by linarith only [ha])
    exact Complex.ofReal_ne_zero.mpr positive.ne'
  refine ⟨left, right, round, ?_, ?_⟩
  · have c := continuous 0 (by simp [closedUpper])
    have limit : Tendsto extension (𝓝[upperPuncture 0] 0) (𝓝 0) := by
      simpa only [ContinuousWithinAt, atZero] using
        c.mono (show upperPuncture 0 ⊆ closedUpper from fun _ h => h.1)
    apply limit.congr'
    filter_upwards [
      (eventually_mem_nhdsWithin : ∀ᶠ u in 𝓝[upperPuncture 0] 0, u ∈ upperPuncture 0),
      nhdsWithin_le_nhds (eventually_ne_nhds marksNe.symm)] with u hu other
    exact onChart u hu.1 hu.2 other
  · have c := continuous (finiteMark a) (by simp [closedUpper, finiteMark_im])
    have limit : Tendsto extension
        (𝓝[upperPuncture (finiteMark a)] (finiteMark a)) (𝓝 ((I : ℂ)⁻¹)) := by
      simpa only [ContinuousWithinAt, atFinite] using
        c.mono (show upperPuncture (finiteMark a) ⊆ closedUpper from fun _ h => h.1)
    apply limit.congr'
    filter_upwards [
      (eventually_mem_nhdsWithin : ∀ᶠ u in 𝓝[upperPuncture (finiteMark a)] (finiteMark a),
        u ∈ upperPuncture (finiteMark a)),
      nhdsWithin_le_nhds (eventually_ne_nhds marksNe)] with u hu other
    exact onChart u hu.1 other hu.2

private theorem eventual_oldImage_lands {a : ℝ} (ha : 1 < a) (φ : NormalizedQuadrilateral a)
    {c : ℂ} (hc : c ∈ doubleSlit) (centers : c = 0 ∨ c = finiteMark a) :
    ∀ᶠ u in 𝓝[upperPuncture c] c, oldImage φ u ∈ quadrilateral ∨ oldImage φ u ∈ slitSide := by
  have inside := (isOpen_doubleSlit.mem_nhds hc : doubleSlit ∈ 𝓝 c)
  have cut : ∀ᶠ u in 𝓝[upperPuncture c] c, 0 ≤ u.im ∧ u ≠ c :=
    eventually_mem_nhdsWithin
  have distCenters : finiteMark a ≠ 0 := by
    have hpos : 0 < (1/a : ℝ) := div_pos zero_lt_one (by linarith only [ha])
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  rcases centers with rfl | rfl
  · filter_upwards [nhdsWithin_le_nhds inside, cut,
      nhdsWithin_le_nhds (eventually_ne_nhds distCenters.symm)] with u hu hcut hother
    exact oldImage_lands φ hu hcut.1 hcut.2 hother
  · filter_upwards [nhdsWithin_le_nhds inside, cut,
      nhdsWithin_le_nhds (eventually_ne_nhds distCenters)] with u hu hcut hother
    exact oldImage_lands φ hu hcut.1 hother hcut.2

private theorem inverse_norm_grows {X : Type*} {l : Filter X} {g : X → ℂ}
    (lim : Tendsto g l (𝓝 0)) (nz : ∀ᶠ x in l, g x ≠ 0) :
    Tendsto (fun x => ‖(g x)⁻¹‖) l atTop := by
  have hnorm : Tendsto (fun x => ‖g x‖) l (𝓝 0) := by simpa using lim.norm
  have above : Tendsto (fun x => ‖g x‖) l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hnorm, nz.mono fun x h => norm_pos_iff.mpr h⟩
  have growth := above.inv_tendsto_nhdsGT_zero
  change Tendsto (fun x => ‖g x‖⁻¹) l atTop at growth
  simpa only [norm_inv] using growth

private theorem im_grows_of_norm {X : Type*} {l : Filter X} {g : X → ℂ} {B : ℝ}
    (lim : Tendsto (fun x => ‖g x‖) l atTop)
    (bounds : ∀ᶠ x in l, |(g x).re| ≤ B ∧ 0 ≤ (g x).im) :
    Tendsto (fun x => (g x).im) l atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_atTop.1 lim (b+B), bounds] with x big xside
  have sum := Complex.norm_le_abs_re_add_abs_im (g x)
  rw [abs_of_nonneg xside.2] at sum
  linarith only [sum, big, xside.1]

theorem infinityHeight_of_compact {a : ℝ} (ha : 1 < a) {φ : NormalizedQuadrilateral a}
    (D : CompactBoundaryData φ) :
    Tendsto (fun u => (oldImage φ u).im) (𝓝[upperPuncture 0] 0) atTop := by
  let Z := oldImage φ
  have sides := eventual_oldImage_lands ha φ (zeroNeighborhood_in_doubleSlit ha
    (zeroNeighborhood_contains ha)) (Or.inl rfl)
  have nonzero : ∀ᶠ u in 𝓝[upperPuncture 0] 0, compactify (Z u) ≠ 0 := by
    filter_upwards [sides] with u hu
    have h := (sideOrInterior_bounds hu).1
    refine inv_ne_zero (fun zero => ?_)
    have imaginary := congrArg Complex.im (show Z u + I = 0 from zero)
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at imaginary
    linarith only [imaginary, h]
  have grow := inverse_norm_grows D.infinityCompact nonzero
  simp only [compactify, inv_inv] at grow
  have bound : ∀ᶠ u in 𝓝[upperPuncture 0] 0, |(Z u + I).re| ≤ 2 ∧ 0 ≤ (Z u + I).im := by
    filter_upwards [sides] with u hu
    obtain ⟨positive, left, right, _⟩ := sideOrInterior_bounds hu
    change 0 ≤ (Z u).re at left
    rw [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, add_zero, abs_of_nonneg left]
    exact ⟨right, by linarith only [positive]⟩
  have height := im_grows_of_norm grow bound
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_atTop.1 height (b+1)] with u h
  simp only [Complex.add_im, Complex.I_im] at h
  linarith only [h]

theorem finiteHeight_of_compact {a : ℝ} (ha : 1 < a) {φ : NormalizedQuadrilateral a}
    (D : CompactBoundaryData φ) :
    Tendsto (fun u => (halfTurn (oldImage φ u)).im)
      (𝓝[upperPuncture (finiteMark a)] (finiteMark a)) atTop := by
  let Z := oldImage φ
  have sides := eventual_oldImage_lands ha φ (finiteNeighborhood_in_doubleSlit
    (finiteNeighborhood_contains ha)) (Or.inr rfl)
  have invC : ContinuousAt (fun z : ℂ => z⁻¹ - I) ((I : ℂ)⁻¹) :=
    (continuousAt_inv₀ (inv_ne_zero I_ne_zero)).sub continuousAt_const
  have zlim : Tendsto Z (𝓝[upperPuncture (finiteMark a)] (finiteMark a)) (𝓝 0) := by
    have transformed := invC.tendsto.comp D.finiteCompact
    change Tendsto (fun u => (compactify (Z u))⁻¹ - I)
      (𝓝[upperPuncture (finiteMark a)] (finiteMark a)) (𝓝 (((I : ℂ)⁻¹)⁻¹ - I)) at transformed
    simpa only [compactify, inv_inv, add_sub_cancel_right, sub_self] using transformed
  have zn : ∀ᶠ u in 𝓝[upperPuncture (finiteMark a)] (finiteMark a), Z u ≠ 0 := by
    filter_upwards [sides] with u h
    intro eq
    have im := (sideOrInterior_bounds h).1
    change 0 < (Z u).im at im
    simp only [eq, Complex.zero_im, lt_self_iff_false] at im
  have growth := inverse_norm_grows zlim zn
  have growth' : Tendsto (fun u => ‖halfTurn (Z u)‖)
      (𝓝[upperPuncture (finiteMark a)] (finiteMark a)) atTop := by
    simpa only [halfTurn, norm_neg] using growth
  apply im_grows_of_norm growth'
  filter_upwards [sides, zn] with u hu hne
  obtain ⟨im, real, _, amount⟩ := sideOrInterior_bounds hu
  have denom : 0 < Complex.normSq (Z u) := Complex.normSq_pos.mpr hne
  have re : (halfTurn (Z u)).re = -((Z u).re / Complex.normSq (Z u)) := by
    rw [halfTurn, Complex.neg_re, Complex.inv_re]
  have nonneg : 0 ≤ (Z u).re / Complex.normSq (Z u) := div_nonneg real denom.le
  refine ⟨?_, ?_⟩
  · rw [re, abs_neg, abs_of_nonneg nonneg]
    exact (div_le_one₀ denom).2 amount
  · rw [halfTurn_im]
    exact div_nonneg im.le denom.le

theorem normalizedEnds_of_compact {a : ℝ} (ha : 1 < a) {φ : NormalizedQuadrilateral a}
    (D : CompactBoundaryData φ) : NormalizedEndData φ :=
  ⟨D.leftSide, D.rightSide, D.roundSide, infinityHeight_of_compact ha D,
    finiteHeight_of_compact ha D⟩

/-- Fully identifies the upper witness and both orders from the ordinary
compactified boundary chart data for BE §7. -/
theorem exists_BE_witness_of_compact_boundary {a : ℝ} (ha : 1 < a)
    (φ : NormalizedQuadrilateral a) (D : CompactBoundaryData φ) :
    let μ := coveringParameter a
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h unitDisk ∧
      (∀ z ∈ unitDisk, h z = 0 ↔ z = -(μ : ℂ)) ∧
      (∀ z ∈ unitDisk, h z = 1 ↔ z = (μ : ℂ)) ∧
      analyticOrderAt h (-(μ : ℂ)) = 2 ∧
      analyticOrderAt (fun z => h z - 1) (μ : ℂ) = 1 ∧ markedRadius h = μ :=
  exists_BE_witness_of_normalized_ends ha φ (normalizedEnds_of_compact ha D)

end
end KiwiLean.R400.BECompactQuadrilateral
