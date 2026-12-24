import KiwiLean.R192.AtomicStableMatrixLaw
import KiwiLean.R192.SphereVolumeLimit
import KiwiLean.R192.CommonCloudVolumeHandoff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# R192 §5: finite Eq. (10) for the actual pushed direction measure

The atomic vectors from the characteristic-law comparison describe
both the deterministic gauge and the exact scalar stable model.
The closed atomic volume identity therefore gives the canonical
half-determinant ratio of the same directional measure.
-/

set_option autoImplicit false

open MeasureTheory Set Matrix
open scoped ENNReal InnerProductSpace

namespace KiwiLean.R192.AtomicSphereVolume

open GaussianLaplaceMixture StablePrimalVolume SphereGaugeApproximation SphereVolumeLimit
open StableAnchorWitness StableMatrixPartitionLaw StableMatrixPositive StableMatrixLaplace
open PositiveStableLaw StableAtomicMatrix StableAtomicPolarVolume AtomicStableMatrixLaw CommonCloudFatou CommonCloudVolumeHandoff
open AtomicGaugeDerivatives AtomicPolarHomogeneity AtomicClosedPolarVolume

noncomputable section

variable {n : ℕ}

private theorem measurable_halfRatio :
    Measurable (fun x : Mat n × Mat n => halfDetRatio x.1 x.2) := by
  have hd : Measurable (fun x : Mat n => x.det) := continuous_id.matrix_det.measurable
  exact (Real.continuous_sqrt.measurable.comp
    ((hd.comp measurable_fst).div (hd.comp measurable_snd))).ennreal_ofReal

/-- Equality of the matrix laws suffices to transport the measurable
half ratio of independent copies, without moment finiteness. -/
theorem independent_halfRatio_congr {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : Ω → Mat n} {Y : Ξ → Mat n} (xm : Measurable X) (ym : Measurable Y)
    (law : μ.map X = ν.map Y) :
    (∫⁻ z, halfDetRatio (X z.1) (X z.2) ∂μ.prod μ) =
      ∫⁻ z, halfDetRatio (Y z.1) (Y z.2) ∂ν.prod ν := by
  let f (x : Mat n × Mat n) := halfDetRatio x.1 x.2
  have fm : Measurable f := measurable_halfRatio
  calc
    _ = ∫⁻ x, f x ∂(μ.prod μ).map (Prod.map X X) :=
      (lintegral_map fm (xm.prodMap xm)).symm
    _ = ∫⁻ x, f x ∂(ν.prod ν).map (Prod.map Y Y) := by
      rw [← Measure.map_prod_map μ μ xm xm, law, Measure.map_prod_map ν ν ym ym]
    _ = _ := lintegral_map fm (ym.prodMap ym)

/-- On an actual product space, positive definiteness factors the
pointwise half ratio and Tonelli then factors its expectation. -/
theorem independent_halfRatio_product {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → Mat n}
    (xm : Measurable X) (pd : ∀ᵐ x ∂μ, (X x).PosDef) :
    (∫⁻ z, halfDetRatio (X z.1) (X z.2) ∂μ.prod μ) =
      (∫⁻ x, ENNReal.ofReal (1 / Real.sqrt (X x).det) ∂μ) *
      (∫⁻ x, ENNReal.ofReal (Real.sqrt (X x).det) ∂μ) := by
  let a (x : Ω) := ENNReal.ofReal (Real.sqrt (X x).det)
  let b (x : Ω) := ENNReal.ofReal (1 / Real.sqrt (X x).det)
  have sqrtM : Measurable (fun x => Real.sqrt (X x).det) :=
    Real.continuous_sqrt.measurable.comp (continuous_id.matrix_det.measurable.comp xm)
  have am : Measurable a := sqrtM.ennreal_ofReal
  have bm : Measurable b := (measurable_const.div sqrtM).ennreal_ofReal
  have pd1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae pd
  have pd2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae pd
  calc
    _ = ∫⁻ z, a z.1 * b z.2 ∂μ.prod μ := by
      apply lintegral_congr_ae
      filter_upwards [pd1, pd2] with z hS hT
      rw [halfDetRatio, Real.sqrt_div hS.det_pos.le]
      unfold a b
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      ring
    _ = _ := (lintegral_prod_mul am.aemeasurable bm.aemeasurable).trans (mul_comm _ _)

variable [Nonempty (Fin n)] {J : Type*} [Fintype J]

omit [Nonempty (Fin n)] in
private theorem spans_of_positive_potential {p : ℝ} (hp : 0 < p) (a : J → Euclidean n)
    (positive : ∀ x ≠ 0, 0 < potential p a x) :
    Submodule.span ℝ (Set.range a) = ⊤ := by
  let V := Submodule.span ℝ (Set.range a)
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hn
  have orth (i : J) : ⟪a i, x⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span (Set.mem_range_self i))
  have hz : potential p a x = 0 := by simp [potential, orth, Real.zero_rpow hp.ne']
  exact (positive x hn).ne' hz

private theorem canonicalHalfRatio_atomic {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (atom : J → Directions n) (w : J → ℝ≥0∞) (wf : ∀ j, w j ≠ ∞)
    (span : Submodule.span ℝ (Set.range (fun j => scaledSphereAtom α (atom j) (w j))) = ⊤) :
    let _ : IsFiniteMeasure (directionAtoms atom w) := finite_directionAtoms atom w wf
    canonicalHalfRatio (directionAtoms atom w) α =
      (∫⁻ x : J → ℝ, ENNReal.ofReal (1 / Real.sqrt
        (atomicMatrix (fun j => scaledSphereAtom α (atom j) (w j)) x).det)
        ∂Measure.pi (fun _ => stableLaw α)) *
      (∫⁻ x : J → ℝ, ENNReal.ofReal (Real.sqrt
        (atomicMatrix (fun j => scaledSphereAtom α (atom j) (w j)) x).det)
        ∂Measure.pi (fun _ => stableLaw α)) := by
  let _ : IsFiniteMeasure (directionAtoms atom w) := finite_directionAtoms atom w wf
  let μ := canonicalLaw (directionAtoms atom w) α (Subtype.val : Directions n → Fin n → ℝ)
  let stableProduct := Measure.pi (fun _ : J => stableLaw α)
  let a := fun j => scaledSphereAtom α (atom j) (w j)
  let Y := atomicMatrix a
  let X : Entries n → Mat n := Matrix.of
  have xm : Measurable X := Matrix.measurable_of _ _ _
  have ym : Measurable Y := measurable_atomicMatrix a
  have dm (i : Fin n) : Measurable (fun u : Directions n => u.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  have _ : IsProbabilityMeasure μ := canonicalLaw_probability _ α Subtype.val dm
  have law : μ.map X = stableProduct.map Y := by
    unfold μ canonicalLaw
    rw [Measure.map_map xm (measurable_canonicalEntries Subtype.val dm)]
    exact weighted_sphere_matrixLaw_eq_atomic hα hα₁ atom w wf
  have ypd : ∀ᵐ x ∂stableProduct, (Y x).PosDef :=
    (stable_atomic_aepos (ι := J) hα hα₁).mono
      (fun x hx => atomicMatrix_posDef a x hx (coordinate_range_span a span))
  change (∫⁻ z, halfDetRatio (X z.1) (X z.2) ∂μ.prod μ) = _
  rw [independent_halfRatio_congr μ stableProduct xm ym law, independent_halfRatio_product stableProduct ym ypd]

/-- Exact Eq. (10) for a positive atomic directional representation
whose gauge is nondegenerate, stated in the form consumed by the
common-cloud Fatou lemma. -/
theorem sphereVolumeProduct_finite_eq10 [DecidableEq J]
    (ν : Measure (Directions n)) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hp : 1 < 2 * α)
    (atom : J → Directions n) (w : J → ℝ≥0∞) (wpos : ∀ j, 0 < w j) (wf : ∀ j, w j ≠ ∞)
    (decompose : ν = directionAtoms atom w)
    (positiveGauge : ∀ x ≠ 0, 0 < directionGauge ν (2 * α) x) :
    sphereVolumeProduct ν (2 * α) =
      ENNReal.ofReal (eq10VolumeFactor n (2 * α)) * canonicalHalfRatio ν α := by
  subst ν
  let a := fun j => scaledSphereAtom α (atom j) (w j)
  have eqGauge (x : Euclidean n) : potential (2 * α) a x =
      directionGauge (directionAtoms atom w) (2 * α) x :=
    weighted_sphere_power_eq_integral hα atom w wf x
  have hp₀ : 0 < 2 * α := by positivity
  have pos (x : Euclidean n) (hx : x ≠ 0) : 0 < potential (2 * α) a x := by
    rw [eqGauge]
    exact positiveGauge x hx
  have span := spans_of_positive_potential hp₀ a pos
  have nz (j : J) : a j ≠ 0 := scaledSphereAtom_ne_zero _ (wpos j).ne' (wf j)
  have _ : Nonempty J := by
    by_contra h
    have _ : IsEmpty J := not_nonempty_iff.mp h
    obtain ⟨x, hx⟩ := exists_ne (0 : Euclidean n)
    simpa [potential] using pos x hx
  have eqBody : sphereBody (directionAtoms atom w) (2 * α) = ballGauge (2 * α) a := by
    ext x
    change directionGauge (directionAtoms atom w) (2 * α) x ≤ 1 ↔ potential (2 * α) a x ≤ 1
    rw [eqGauge]
  rw [sphereVolumeProduct, eqBody, atomic_closed_eq10 a nz span hα hα₁ hp]
  rw [canonicalHalfRatio_atomic hα hα₁ atom w wf span]
  rfl

end
end KiwiLean.R192.AtomicSphereVolume
