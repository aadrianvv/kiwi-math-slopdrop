import KiwiLean.R193LargeVolume
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# R193 §3: primitive splitting and the central-section volume comparison

The split uses the actual integral levels of a primitive functional.
Both the normalized lattice covolume and the volume use the same Haar
scalar in split coordinates, which cancels. The only section-volume
input is explicitly the central-max inequality on parallel slices.
-/

open Module MeasureTheory Measure Set
open scoped Classical ENNReal NNReal Pointwise

namespace KiwiLean.R193SectionVolume

open R193LargeVolume (IntegralOn PrimitiveOn sectionLattice kernelProjection
  kernelProjection_apply_coe kernelProjection_mem_sectionLattice)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Split along a chosen first-level lattice vector, without Euclidean
normalization: the last coordinate is exactly evaluation by the normal. -/
def primitiveSplit (f : Dual ℝ E) (v : E) (hv : f v = 1) : E ≃ₗ[ℝ] f.ker × ℝ where
  toLinearMap := (kernelProjection f v hv).prod f
  invFun y := (y.1 : E) + y.2 • v
  left_inv x := by
    change (x - f x • v) + f x • v = x
    abel
  right_inv := by
    rintro ⟨x, t⟩
    have hfx : f (x : E) = 0 := x.property
    have hft : f ((x : E) + t • v) = t := by
      rw [map_add, hfx, map_smul, smul_eq_mul, hv, mul_one, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change ((x : E) + t • v) - f ((x : E) + t • v) • v = (x : E)
      rw [hft, add_sub_cancel_right]
    · exact hft

@[simp] theorem primitiveSplit_fst (f : Dual ℝ E) (v : E) (hv : f v = 1) (x : E) :
    (primitiveSplit f v hv x).1 = kernelProjection f v hv x := rfl

@[simp] theorem primitiveSplit_snd (f : Dual ℝ E) (v : E) (hv : f v = 1) (x : E) :
    (primitiveSplit f v hv x).2 = f x := rfl

@[simp] theorem primitiveSplit_symm_apply (f : Dual ℝ E) (v : E) (hv : f v = 1) (y : f.ker × ℝ) :
    (primitiveSplit f v hv).symm y = (y.1 : E) + y.2 • v := rfl

/-- The primitive split sends the actual lattice to the product of the
actual section lattice with the integer levels, not a sublattice. -/
theorem primitiveSplit_mem_lattice_iff (L : Submodule ℤ E) (f : Dual ℝ E)
    (hf : IntegralOn L f) {v : E} (hv : v ∈ L) (hv1 : f v = 1) (x : E) :
    x ∈ L ↔ (primitiveSplit f v hv1 x).1 ∈ sectionLattice L f ∧
      (∃ m : ℤ, (primitiveSplit f v hv1 x).2 = (m : ℝ)) := by
  constructor
  · intro hx
    exact ⟨kernelProjection_mem_sectionLattice L f hf hv hv1 hx, hf x hx⟩
  · rintro ⟨hx, m, hm⟩
    have hback := (primitiveSplit f v hv1).symm_apply_apply x
    rw [primitiveSplit_symm_apply, hm, Int.cast_smul_eq_zsmul] at hback
    exact hback ▸ L.add_mem (show ((primitiveSplit f v hv1 x).1 : E) ∈ L from hx)
      (L.smul_mem m hv)

private theorem int_translate_mem_unit (t : ℝ) (m : ℤ) :
    (m : ℝ) + t ∈ Ico (0 : ℝ) 1 ↔ m = -⌊t⌋ := by
  rw [← Int.floor_eq_zero_iff, Int.floor_intCast_add]
  omega

/-- Pointwise fundamental-domain identity for the product of a section
cell and the half-open unit interval, pulled back by the primitive split. -/
theorem primitiveSplit_unique_translate (L : Submodule ℤ E) (f : Dual ℝ E)
    (hf : IntegralOn L f) {v : E} (hv : v ∈ L) (hv1 : f v = 1)
    (F : Set f.ker) (hF : ∀ x : f.ker, ∃! z : sectionLattice L f, z +ᵥ x ∈ F)
    (x : E) :
    ∃! z : L, z +ᵥ x ∈ primitiveSplit f v hv1 ⁻¹' (F ×ˢ Ico (0 : ℝ) 1) := by
  let e := primitiveSplit f v hv1
  let t := (e x).2
  let m : ℤ := -⌊t⌋
  obtain ⟨y, hy, hUnique⟩ := hF (e x).1
  let a : f.ker × ℝ := ((y : f.ker), (m : ℝ))
  have ha : e.symm a ∈ L := by
    apply (primitiveSplit_mem_lattice_iff L f hf hv hv1 _).mpr
    change (e (e.symm a)).1 ∈ sectionLattice L f ∧ ∃ m : ℤ, (e (e.symm a)).2 = (m : ℝ)
    rw [e.apply_symm_apply]
    exact ⟨y.property, ⟨m, rfl⟩⟩
  let z : L := ⟨e.symm a, ha⟩
  have hz : e (z : E) = a := e.apply_symm_apply a
  refine ⟨z, ?_, ?_⟩
  · change e ((z : E) + x) ∈ F ×ˢ Ico (0 : ℝ) 1
    rw [map_add, hz]
    exact ⟨hy, (int_translate_mem_unit t m).mpr rfl⟩
  · intro w hw
    change e ((w : E) + x) ∈ F ×ˢ Ico (0 : ℝ) 1 at hw
    rw [map_add] at hw
    obtain ⟨h1, b, h2⟩ := (primitiveSplit_mem_lattice_iff L f hf hv hv1 _).mp w.property
    let w1 : sectionLattice L f := ⟨(e (w : E)).1, h1⟩
    have hFirst : w1 = y := hUnique w1 hw.1
    have hSecond : (e (w : E)).2 = (m : ℝ) := by
      change (e (w : E)).2 = (b : ℝ) at h2
      have hw2 := hw.2
      change (e (w : E)).2 + t ∈ Ico (0 : ℝ) 1 at hw2
      rw [h2] at hw2 ⊢
      rw [(int_translate_mem_unit t b).mp hw2]
    apply Subtype.ext
    apply e.injective
    rw [hz]
    exact Prod.ext (congrArg Subtype.val hFirst) hSecond

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def splitHaarScalar (f : Dual ℝ E) (v : E) (hv1 : f v = 1)
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure f.ker) [ν.IsAddHaarMeasure] : ℝ≥0 := by
  let e := primitiveSplit f v hv1
  have : (μ.map e).IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  exact addHaarScalarFactor (μ.map e) (ν.prod (volume : Measure ℝ))

private theorem split_map_eq_smul (f : Dual ℝ E) (v : E) (hv1 : f v = 1)
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure f.ker) [ν.IsAddHaarMeasure] :
    μ.map (primitiveSplit f v hv1) = splitHaarScalar f v hv1 μ ν • (ν.prod (volume : Measure ℝ)) := by
  let e := primitiveSplit f v hv1
  have : (μ.map e).IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  exact isAddLeftInvariant_eq_smul (μ.map e) (ν.prod (volume : Measure ℝ))

private theorem splitHaarScalar_pos (f : Dual ℝ E) (v : E) (hv1 : f v = 1)
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure f.ker) [ν.IsAddHaarMeasure] :
    0 < splitHaarScalar f v hv1 μ ν := by
  let e := primitiveSplit f v hv1
  have : (μ.map e).IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  exact addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map e) (ν.prod (volume : Measure ℝ))

/-- The primitive-coordinate Jacobian is exactly the scalar relating the
two covolumes. It cancels after dividing volume by covolume. -/
theorem covolume_eq_split_scalar_mul (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : Dual ℝ E) (hf : IntegralOn L f) {v : E} (hv : v ∈ L) (hv1 : f v = 1)
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure f.ker) [ν.IsAddHaarMeasure] :
    ZLattice.covolume L μ =
      (splitHaarScalar f v hv1 μ ν : ℝ) * ZLattice.covolume (sectionLattice L f) ν := by
  let Γ := sectionLattice L f
  let e := primitiveSplit f v hv1
  have : DiscreteTopology Γ :=
    ZLattice.comap_discreteTopology ℝ L f.ker.subtype.continuous_of_finiteDimensional f.ker.subtype_injective
  have : IsZLattice ℝ Γ := ⟨R193LargeVolume.section_lattice_spans L
    IsZLattice.span_top f hf ⟨v, hv, hv1⟩⟩
  let b := Free.chooseBasis ℤ Γ
  let B := b.ofZLatticeBasis ℝ
  let F := ZSpan.fundamentalDomain B
  let J := Ico (0 : ℝ) 1
  have hF : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet B
  have hUnique (x : f.ker) : ∃! z : Γ, z +ᵥ x ∈ F := by
    rw [← b.ofZLatticeBasis_span ℝ]
    exact ZSpan.exist_unique_vadd_mem_fundamentalDomain B x
  have hFJ : MeasurableSet (F ×ˢ J) := hF.prod measurableSet_Ico
  have he : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have hQ : IsAddFundamentalDomain L (e ⁻¹' (F ×ˢ J)) μ :=
    IsAddFundamentalDomain.mk' (he hFJ).nullMeasurableSet
      (primitiveSplit_unique_translate L f hf hv hv1 F hUnique)
  have hVolQ : μ (e ⁻¹' (F ×ˢ J)) = (splitHaarScalar f v hv1 μ ν : ℝ≥0∞) * ν F := calc
    _ = (μ.map e) (F ×ˢ J) := (Measure.map_apply he hFJ).symm
    _ = _ := by
      rw [show μ.map e = _ from split_map_eq_smul f v hv1 μ ν, Measure.smul_apply, Measure.prod_prod]
      simp [J, Real.volume_Ico]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hQ,
    ZLattice.covolume_eq_measure_fundamentalDomain Γ ν (ZLattice.isAddFundamentalDomain b ν)]
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using congrArg ENNReal.toReal hVolQ

/-- A genuine parallel slice integral in split coordinates, measured in
the fixed kernel's Haar measure. -/
def parallelSlice (A : Set E) (f : Dual ℝ E) (v : E) (t : ℝ) : Set f.ker :=
  {x | (x : E) + t • v ∈ A}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem parallelSlice_zero (A : Set E) (f : Dual ℝ E) (v : E) :
    parallelSlice A f v 0 = f.ker.subtype ⁻¹' A := by
  ext x
  simp [parallelSlice]

/-- Product Fubini for the section-volume bound. The explicit
central-max assumption is exactly where Brunn–Minkowski is used. -/
theorem split_volume_le_width_mul_central (A : Set E) (hA : IsCompact A)
    (f : Dual ℝ E) {v : E} (hv1 : f v = 1) (ν : Measure f.ker) [ν.IsAddHaarMeasure]
    {h : ℝ} (hh : 0 ≤ h) (hWidth : ∀ x ∈ A, |f x| ≤ h)
    (hCentral : ∀ t : ℝ, ν (parallelSlice A f v t) ≤ ν (f.ker.subtype ⁻¹' A)) :
    (ν.prod (volume : Measure ℝ)).real ((primitiveSplit f v hv1).symm ⁻¹' A) ≤
      2*h * ν.real (f.ker.subtype ⁻¹' A) := by
  let e := primitiveSplit f v hv1
  let S := e.symm ⁻¹' A
  let U := f.ker.subtype ⁻¹' A
  let J := Icc (-h) h
  have hS : MeasurableSet S := e.symm.toContinuousLinearEquiv.continuous.measurable hA.isClosed.measurableSet
  have hU : IsCompact U :=
    (f.ker.isClosedEmbedding_subtype f.ker.closed_of_finiteDimensional).isCompact_preimage hA
  have hμ : (ν.prod (volume : Measure ℝ)) S ≤ ν U * ENNReal.ofReal (2*h) := by
    rw [Measure.prod_apply_symm hS]
    calc
      _ ≤ ∫⁻ t : ℝ, J.indicator (fun _ => ν U) t ∂volume := by
        apply lintegral_mono
        intro t
        change ν (parallelSlice A f v t) ≤ _
        by_cases ht : t ∈ J
        · rw [Set.indicator_of_mem ht]
          exact hCentral t
        · rw [Set.indicator_of_notMem ht]
          have hEmpty : parallelSlice A f v t = ∅ := by
            apply Set.eq_empty_of_forall_notMem
            intro x hx
            have hfx : f (x : E) = 0 := x.property
            have hft : f ((x : E) + t • v) = t := by
              rw [map_add, hfx, map_smul, smul_eq_mul, hv1, mul_one, zero_add]
            have hB := hWidth _ hx
            rw [hft] at hB
            exact ht (abs_le.mp hB)
          rw [hEmpty, measure_empty]
      _ = _ := by
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
        congr 2
        ring
  have hFinite : ν U * ENNReal.ofReal (2*h) ≠ ∞ :=
    (ENNReal.mul_lt_top hU.measure_lt_top ENNReal.ofReal_lt_top).ne
  have hBound := ENNReal.toReal_mono hFinite hμ
  rw [mul_comm (2*h)]
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*h)]
    using hBound

/-- The exact normalized section-volume comparison (9). The only
geometric estimate supplied here is central-max for actual parallel
slices; the primitive-level covolume scaling and Fubini are proved. -/
theorem normalized_section_volume_comparison
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Set E) (hA : IsCompact A) (f : Dual ℝ E) (hf : IntegralOn L f)
    {v : E} (hv : v ∈ L) (hv1 : f v = 1)
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure f.ker) [ν.IsAddHaarMeasure]
    {h : ℝ} (hh : 0 ≤ h) (hWidth : ∀ x ∈ A, |f x| ≤ h)
    (hCentral : ∀ t : ℝ, ν (parallelSlice A f v t) ≤ ν (f.ker.subtype ⁻¹' A)) :
    μ.real A / ZLattice.covolume L μ ≤
      2*h * (ν.real (f.ker.subtype ⁻¹' A) / ZLattice.covolume (sectionLattice L f) ν) := by
  let e := primitiveSplit f v hv1
  let S := e.symm ⁻¹' A
  let C := splitHaarScalar f v hv1 μ ν
  have hPos : 0 < C := splitHaarScalar_pos f v hv1 μ ν
  have hPosR : (0 : ℝ) < C := by exact_mod_cast hPos
  have hSM : MeasurableSet S := e.symm.toContinuousLinearEquiv.continuous.measurable hA.isClosed.measurableSet
  have hEM : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have hMeas : μ A = (C : ℝ≥0∞) * (ν.prod (volume : Measure ℝ)) S := calc
    _ = (μ.map e) S := by rw [Measure.map_apply hEM hSM]; simp [S, preimage_preimage]
    _ = _ := by
      rw [show μ.map e = C • (ν.prod (volume : Measure ℝ)) from split_map_eq_smul f v hv1 μ ν, Measure.smul_apply]
      rfl
  have hReal : μ.real A = (C : ℝ) * (ν.prod (volume : Measure ℝ)).real S := by
    simp only [measureReal_def, hMeas, ENNReal.toReal_mul, ENNReal.coe_toReal]
  let Γ := sectionLattice L f
  have : DiscreteTopology Γ :=
    ZLattice.comap_discreteTopology ℝ L f.ker.subtype.continuous_of_finiteDimensional f.ker.subtype_injective
  have : IsZLattice ℝ Γ := ⟨R193LargeVolume.section_lattice_spans L
    IsZLattice.span_top f hf ⟨v, hv, hv1⟩⟩
  have hCov : ZLattice.covolume L μ = (C : ℝ) * ZLattice.covolume Γ ν :=
    covolume_eq_split_scalar_mul L f hf hv hv1 μ ν
  rw [hReal, hCov, mul_div_mul_left _ _ hPosR.ne']
  calc
    _ ≤ (2*h * ν.real (f.ker.subtype ⁻¹' A)) / ZLattice.covolume Γ ν :=
      div_le_div_of_nonneg_right (split_volume_le_width_mul_central A hA f hv1 ν hh hWidth hCentral)
        (ZLattice.covolume_pos Γ ν).le
    _ = _ := by rw [mul_div_assoc]

/-- The equal-volume difference-body instance of Brunn–Minkowski.
It is explicit because this theorem is not available in the pinned
Mathlib cone. Only compact convex input sets are needed. -/
def MidpointDifferenceVolumeBound {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [MeasurableSpace V] (ν : Measure V) : Prop :=
  ∀ B : Set V, IsCompact B → Convex ℝ B → ν B ≤ ν ((1/2 : ℝ) • (B-B))

omit [BorelSpace E] in
/-- Derive the actual central-max comparison for all parallel slices
from the equal-volume Brunn–Minkowski input. The midpoint of one slice
point and the negative of another is in the central slice. -/
theorem parallel_slices_le_central_of_midpoint_difference
    (A : Set E) (hA : IsCompact A) (hConv : Convex ℝ A) (hSym : ∀ x ∈ A, -x ∈ A)
    (f : Dual ℝ E) (v : E) (ν : Measure f.ker)
    (hDiff : MidpointDifferenceVolumeBound ν) (t : ℝ) :
    ν (parallelSlice A f v t) ≤ ν (f.ker.subtype ⁻¹' A) := by
  let B := parallelSlice A f v t
  let C := (fun x : E => x - t • v) '' A
  have hEq : B = f.ker.subtype ⁻¹' C := by
    ext x
    constructor
    · intro hx
      refine ⟨(x : E) + t • v, hx, ?_⟩
      simp only [add_sub_cancel_right, Submodule.subtype_apply]
    · rintro ⟨y, hy, heq⟩
      change y - t • v = (x : E) at heq
      change (x : E) + t • v ∈ A
      rw [← heq, sub_add_cancel]
      exact hy
  have hBC : IsCompact B := by
    rw [hEq]
    exact (f.ker.isClosedEmbedding_subtype f.ker.closed_of_finiteDimensional).isCompact_preimage
      (hA.image (continuous_id.sub continuous_const))
  have hBConv : Convex ℝ B := by
    rw [hEq]
    have hC : Convex ℝ C := by
      simpa only [C, sub_eq_add_neg, add_comm] using hConv.translate (-(t • v))
    exact hC.linear_preimage f.ker.subtype
  have hIn : (1/2 : ℝ) • (B-B) ⊆ f.ker.subtype ⁻¹' A := by
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    change (1/2 : ℝ) • ((x : E) - (y : E)) ∈ A
    have hMid := hConv hx (hSym _ hy) (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) + 1/2 = 1)
    convert hMid using 1
    simp only [smul_sub, smul_neg, smul_add]
    abel
  exact (hDiff B hBC hBConv).trans (measure_mono hIn)

/-- (9) with only the equal-volume instance of Brunn–Minkowski left
external. The central-max consequence is proved here rather than
assumed for the chosen sections. -/
theorem normalized_section_volume_of_midpoint_difference
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Set E) (hA : IsCompact A) (hConv : Convex ℝ A) (hSym : ∀ x ∈ A, -x ∈ A)
    (f : Dual ℝ E) (hf : IntegralOn L f) {v : E} (hv : v ∈ L) (hv1 : f v = 1)
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure f.ker) [ν.IsAddHaarMeasure]
    {h : ℝ} (hh : 0 ≤ h) (hWidth : ∀ x ∈ A, |f x| ≤ h)
    (hDiff : MidpointDifferenceVolumeBound ν) :
    μ.real A / ZLattice.covolume L μ ≤
      2*h * (ν.real (f.ker.subtype ⁻¹' A) / ZLattice.covolume (sectionLattice L f) ν) :=
  normalized_section_volume_comparison L A hA f hf hv hv1 μ ν hh hWidth
    (parallel_slices_le_central_of_midpoint_difference A hA hConv hSym f v ν hDiff)

end KiwiLean.R193SectionVolume
