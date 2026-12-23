import KiwiLean.S0006.Sections
import KiwiLean.S0006.BandMass
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! S0006: the coordinate product body is the original Euclidean hourglass,
via the L2 product, with volume and convexity preserved. -/
namespace KiwiLean.S0006
open scoped InnerProductSpace symmDiff
open Set MeasureTheory WithLp
set_option linter.unusedSectionVars false

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

noncomputable def axis (F : Type*) [NormedAddCommGroup F] : WithLp 2 (ℝ × F) := toLp 2 (1,0)

lemma axis_unit : ‖axis F‖ = 1 := by
  simp [axis]

lemma axial_coord (p : ℝ × F) : axial (axis F) (toLp 2 p) = p.1 := by
  simp [axis, WithLp.prod_inner_apply, RCLike.inner_apply]

lemma transverse_coord (p : ℝ × F) : transverse (axis F) (toLp 2 p) = toLp 2 (0,p.2) := by
  rw [transverse_apply, axial_coord]
  apply congrArg (toLp 2)
  ext <;> simp [axis]

lemma coord_norm_sq (p : ℝ × F) : ‖toLp 2 p‖^2 = p.1^2+‖p.2‖^2 := by
  simpa [Real.norm_eq_abs,sq_abs] using WithLp.prod_norm_sq_eq_of_L2 (toLp 2 p)

lemma coord_body (p : ℝ × F) : toLp 2 p ∈ hourglass (axis F) ↔ p ∈ productBody F := by
  change gauge (axial (axis F)) (toLp 2 p) ≤ 1 ↔ _
  rw [gauge_unit_iff, axial_coord]
  exact slice_iff p.1 ‖toLp 2 p‖ (‖p.2‖^2) (norm_nonneg _) (sq_nonneg _) (coord_norm_sq p)

lemma coord_height_good (p : ℝ × F) (hp : p ∉ latitudeTail F) :
    (axial (axis F) (toLp 2 p))^2 ≤ (4/9:ℝ)*‖toLp 2 p‖^2 := by
  rw [axial_coord,coord_norm_sq]
  exact (lt_of_not_ge hp).le

lemma unit_transverse_coord (p : ℝ × F) : transUnit (axis F) (toLp 2 p) =
    toLp 2 (0,(‖p.2‖⁻¹:ℝ) • p.2) := by
  rw [transUnit,transverse_coord]
  rw [WithLp.norm_toLp_snd, ← WithLp.toLp_smul]
  apply congrArg (toLp 2)
  ext <;> simp

lemma transInner_coord (p q : ℝ × F) :
    ⟪transUnit (axis F) (toLp 2 p),transUnit (axis F) (toLp 2 q)⟫_ℝ =
      ⟪(‖p.2‖⁻¹:ℝ) • p.2,(‖q.2‖⁻¹:ℝ) • q.2⟫_ℝ := by
  rw [unit_transverse_coord,unit_transverse_coord]
  simp [WithLp.prod_inner_apply]

lemma bad_volume_equiv (A : Set (WithLp 2 (ℝ × F))) (hA : MeasurableSet A) :
    (volume : Measure (ℝ × F)) ((toLp 2) ⁻¹' A) = volume A := by
  calc
    _ = Measure.map (toLp 2) volume A := (Measure.map_apply (WithLp.volume_preserving_toLp ℝ F).measurable hA).symm
    _ = _ := by rw [(WithLp.volume_preserving_toLp ℝ F).map_eq]

theorem euclidean_body_distance (hn : 250*rho^(Module.finrank ℝ F) ≤ 1/3)
    {D : Set (WithLp 2 (ℝ × F))} (hDc : IsCompact D) (hDv : Convex ℝ D) :
    volume.real (hourglass (axis F))/10 ≤ volume.real (hourglass (axis F) ∆ D) := by
  let D' := (toLp 2) ⁻¹' D
  have hD' : D' = (ofLp (p:=2)) '' D := by
    ext x; constructor
    · intro hx; exact ⟨toLp 2 x, hx, rfl⟩
    · rintro ⟨w,hw,rfl⟩; exact hw
  have hDc' : IsCompact D' := by
    rw [hD']; exact hDc.image (WithLp.prod_continuous_ofLp _ _ _)
  have hDv' : Convex ℝ D' := hDv.linear_preimage (WithLp.linearEquiv 2 ℝ (ℝ × F)).symm.toLinearMap
  have h := productBody_distance (F := F) hn hDc' hDv'
  have hbody : (toLp 2) ⁻¹' hourglass (axis F) = productBody F := Set.ext coord_body
  have hsymm : (toLp 2) ⁻¹' (hourglass (axis F) ∆ D) = productBody F ∆ D' := by
    ext p; simp [mem_symmDiff, hbody, D']
  have hv₁ := bad_volume_equiv (hourglass (axis F)) (hourglass_closed _).measurableSet
  have hv₂ := bad_volume_equiv (hourglass (axis F) ∆ D)
    ((hourglass_closed _).measurableSet.symmDiff hDc.isClosed.measurableSet)
  rw [hbody] at hv₁
  rw [hsymm] at hv₂
  simp only [measureReal_def] at h ⊢
  rwa [hv₁,hv₂] at h

end KiwiLean.S0006
