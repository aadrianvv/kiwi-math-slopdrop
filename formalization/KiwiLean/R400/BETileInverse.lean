import KiwiLean.R400.BEProperInverse
import KiwiLean.R400.BESymmetricTile

/-!
# The compact Jordan chart realizes the doubled BE tile

The preimage of an ordinary tile point is finite, by the omitted
vertex property. The lower horizontal edge of the quadrilateral is
exactly what prevents this inverse from landing in the removed slit.
-/

namespace KiwiLean.R400.BETileInverse

open Complex Set Filter Topology Bornology Function
open BECompactQuadrilateral BEJordanBoundary BEFiniteFrontier ReflectedSlit
open BEWallReflection BECuspCharts BEOrderedNormalization BEProperInverse
open BESymmetricTile ThetaSlitBridge RealSeamReflection
open scoped Topology ComplexConjugate

noncomputable section

private theorem exterior_symmetric {a : ℝ} (φ : NormalizedQuadrilateral a)
    {z : ℂ} (hz : z ∈ exteriorAway a) :
    exteriorMap thetaUpperModularData φ (conj z) =
      conj (exteriorMap thetaUpperModularData φ z) := by
  unfold exteriorMap
  rcases lt_trichotomy z.im 0 with neg | real | pos
  · have hc : 0 ≤ (conj z).im := by rw [conj_im]; linarith
    rw [reflectReal_eq_of_neg neg, reflectReal_eq_of_nonneg hc, conj_conj]
  · rw [conj_eq_iff_im.mpr real, reflectReal_eq_of_nonneg real.ge]
    exact (conj_eq_iff_im.mpr
      (modular_real_on_slitSide thetaUpperModularData (φ.mapsSides z hz real))).symm
  · have hc : (conj z).im < 0 := by rw [conj_im]; linarith
    rw [reflectReal_eq_of_neg hc, reflectReal_eq_of_nonneg pos.le, conj_conj]

private theorem chart_tile {a : ℝ} (φ : NormalizedQuadrilateral a)
    {z : ℂ} (hz : z ∈ exteriorAway a) (above : 0 ≤ z.im) : φ.chart z ∈ tile := by
  rw [tile_iff]
  rcases above.eq_or_lt with real | pos
  · exact Or.inr (φ.mapsSides _ hz real.symm)
  · exact Or.inl (φ.mapsQuadrilateral pos)

private theorem side_preimage_real {a : ℝ} (φ : NormalizedQuadrilateral a)
    {z : ℂ} (above : 0 ≤ z.im) (wall : φ.chart z ∈ slitSide) : conj z = z := by
  apply conj_eq_iff_im.mpr
  by_contra ne
  obtain ⟨_, left, right, arc⟩ := φ.mapsQuadrilateral (show 0 < z.im from
    lt_of_le_of_ne above (Ne.symm ne))
  rcases wall.2 with e | e | e <;> linarith

variable {b₀ b₁ b₂ : ℝ} (h₁ : b₁ < b₂) (F : OrderedChart b₀ b₁ b₂)

private theorem exterior_of_chart
    (bottom : ∀ t : ℝ, b₁ ≤ t → t ≤ b₂ → (F.chart (t:ℂ)).im = 0)
    {z : ℂ} (image : (normalize h₁ F).chart z ∈ tile) :
    z ∈ exteriorAway (parameter b₀ b₁ b₂) := by
  have above : 0 < (F.chart (affine b₁ b₂ z)).im := image.1
  constructor
  · by_contra bad
    change ¬ (z.im ≠ 0 ∨ z.re < -1 ∨ 1 < z.re) at bad
    push Not at bad
    obtain ⟨real, lo, hi⟩ := bad
    have e : z = (z.re:ℂ) := Complex.ext rfl real
    let x := slope b₁ b₂ * z.re + center b₁ b₂
    have xl : b₁ ≤ x := (affine_minus_one b₁ b₂).symm.trans_le
      ((affine_real_strictMono h₁).monotone lo)
    have xh : x ≤ b₂ := ((affine_real_strictMono h₁).monotone hi).trans_eq
      (affine_one b₁ b₂)
    have aff : affine b₁ b₂ z = (x:ℂ) :=
      (congrArg (affine b₁ b₂) e).trans (affine_real _ _ _)
    rw [aff, bottom x xl xh] at above
    exact lt_irrefl _ above
  · intro eq
    change z = -(parameter b₀ b₁ b₂:ℂ) at eq
    rw [eq, ← Complex.ofReal_neg, affine_real, affine_minus_parameter h₁, F.atLeftCusp,
      zero_im] at above
    exact lt_irrefl _ above

private def unAffine (b₁ b₂ : ℝ) (z : ℂ) : ℂ :=
  (z - (center b₁ b₂:ℂ)) / (slope b₁ b₂:ℂ)

include h₁ in
private theorem aff_undo (z : ℂ) : affine b₁ b₂ (unAffine b₁ b₂ z) = z := by
  have nz := ofReal_ne_zero.mpr (slope_pos h₁).ne'
  simp [affine, unAffine, mul_div_cancel₀ _ nz]

include h₁ in
private theorem undo_aff (z : ℂ) : unAffine b₁ b₂ (affine b₁ b₂ z) = z := by
  have nz := ofReal_ne_zero.mpr (slope_pos h₁).ne'
  rw [unAffine, affine, add_sub_cancel_right, mul_div_cancel_left₀ _ nz]

theorem coordinates {f : ℂ → ℂ}
    (hc : ContinuousOn f closedUpper)
    (bij : BijOn f closedUpper (closure compactDomain \ {0}))
    (hinf : Tendsto f (cobounded ℂ ⊓ 𝓟 closedUpper) (𝓝 0))
    (eq : F.chart = undo ∘ f)
    (bottom : ∀ t : ℝ, b₁ ≤ t → t ≤ b₂ → (F.chart (t:ℂ)).im = 0) :
    ∃ G : ℂ → ℂ, Coordinates (exteriorAway (parameter b₀ b₁ b₂))
      (exteriorMap thetaUpperModularData (normalize h₁ F)) G := by
  let φ := normalize h₁ F
  let G := unAffine b₁ b₂ ∘ invFunOn f closedUpper ∘ compactify
  have cont : ContinuousOn G tile := by
    have ca : Continuous (unAffine b₁ b₂) := by unfold unAffine; fun_prop
    have closed : IsClosed closedUpper := isClosed_le continuous_const Complex.continuous_im
    exact ca.comp_continuousOn
      ((inverse_continuous closed hc bij hinf).comp compactify_cont compactify_target)
  have above {w : ℂ} (hw : w ∈ tile) : 0 ≤ (G w).im := by
    have pre := bij.surjOn.mapsTo_invFunOn (compactify_target hw)
    have hi : 0 ≤ (affine b₁ b₂ (G w)).im := by
      rw [show G w = unAffine b₁ b₂ (invFunOn f closedUpper (compactify w)) from rfl, aff_undo h₁]
      exact pre
    rw [affine_im] at hi
    exact nonneg_of_mul_nonneg_right hi (slope_pos h₁)
  have proj {w : ℂ} (hw : w ∈ tile) : φ.chart (G w) = w := by
    have id := bij.invOn_invFunOn.2 (compactify_target hw)
    change F.chart (affine b₁ b₂ (unAffine b₁ b₂ (invFunOn f closedUpper (compactify w)))) = w
    rw [aff_undo h₁, eq, comp_apply, id, undo_compactify]
  have pre {z : ℂ} (hz : 0 ≤ z.im) : G (φ.chart z) = z := by
    have hu : affine b₁ b₂ z ∈ closedUpper := by
      change 0 ≤ (affine b₁ b₂ z).im
      rw [affine_im]
      exact mul_nonneg (slope_pos h₁).le hz
    have id := bij.invOn_invFunOn.1 hu
    change unAffine b₁ b₂ (invFunOn f closedUpper (compactify (F.chart (affine b₁ b₂ z)))) = z
    rw [eq, comp_apply, compactify_undo, id, undo_aff h₁]
  refine ⟨G, exteriorAway_conj _, fun _ hz => exterior_symmetric _ hz, cont, ?_, ?_, ?_, ?_⟩
  · intro w hw
    apply exterior_of_chart h₁ F bottom
    change φ.chart (G w) ∈ tile
    rwa [proj hw]
  · intro w hw
    have mem := (tile_iff w).mpr (Or.inr hw)
    exact side_preimage_real φ (above mem) (by rwa [proj mem])
  · intro w hw
    change reflectReal (unreflected thetaUpperModularData φ) (G w) = _
    rw [reflectReal_eq_of_nonneg (above hw), unreflected, comp_apply, proj hw]
  · intro z hz
    rcases le_or_gt 0 z.im with up | down
    · exact ⟨φ.chart z, chart_tile φ hz up, Or.inl (pre up).symm⟩
    · have up : 0 ≤ (conj z).im := by rw [conj_im]; linarith
      refine ⟨φ.chart (conj z), chart_tile φ (exteriorAway_conj _ hz) up, Or.inr ?_⟩
      rw [pre up, conj_conj]

end
end KiwiLean.R400.BETileInverse
