import KiwiLean.P5d.HaarGaussian

/-! Move the scalar normalization out of the coefficient alphabet:
the one-letter input to the density inequality is the very same
Gaussian endpoint law at every dyadic resolution. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section

variable {E I : Type} [MeasurableSpace E] [Fintype I]
    {μ ν ρ ξ : Measure E} {s : ℝ} {d m k : ℕ} {B : ProbabilityMeasure (WalkPath d)}

def GridCoding.change [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (C : GridCoding B m s I ρ ξ) {f g : E → E}
    (hf : MeasurePreserving f μ ρ) (hg : MeasurePreserving g ξ ν)
    (hi : Function.LeftInverse f g) : GridCoding B m s I μ ν where
  encode w i := g (C.encode w i)
  encode_meas := measurable_pi_iff.mpr (fun i ↦
    hg.measurable.comp ((measurable_pi_apply i).comp C.encode_meas))
  encode_map := by
    let T (v : I → E) := fun i ↦ g (v i)
    have ht : MeasurePreserving T (Measure.pi (fun _ : I ↦ ξ)) (Measure.pi (fun _ : I ↦ ν)) :=
      measurePreserving_pi (fun _ ↦ ξ) (fun _ ↦ ν) (f := fun _ ↦ g) (fun _ ↦ hg)
    exact (ht.comp (show MeasurePreserving C.encode (B : Measure (WalkPath d)) _
      from ⟨C.encode_meas,C.encode_map⟩)).map_eq
  decode w := C.decode (fun i ↦ f (w i))
  decode_meas := C.decode_meas.comp
    (measurable_pi_iff.mpr (fun i ↦ hf.measurable.comp (measurable_pi_apply i)))
  decode_map := by
    let T (v : I → E) := fun i ↦ f (v i)
    have ht : MeasurePreserving T (Measure.pi (fun _ : I ↦ μ)) (Measure.pi (fun _ : I ↦ ρ)) :=
      measurePreserving_pi (fun _ ↦ μ) (fun _ ↦ ρ) (f := fun _ ↦ f) (fun _ ↦ hf)
    change (Measure.pi (fun _ : I ↦ μ)).map (C.decode ∘ T) = _
    rw [← Measure.map_map C.decode_meas ht.measurable,ht.map_eq,C.decode_map]
  support := C.support
  locality i hi' z w hz :=
    C.locality i hi' _ _ (fun j hj ↦ congrArg f (hz j hj))
  sheared w := by
    have he : (fun i ↦ f (g (C.encode w i))) = C.encode w := funext (fun _ ↦ hi _)
    rw [he]
    exact C.sheared w

def expand (N : ℕ) (d : ℕ) : VectorD d →L[ℝ] VectorD d :=
  Real.sqrt N • ContinuousLinearMap.id ℝ (VectorD d)

theorem shrink_expand {N : ℕ} (hN : 0 < N) :
    Function.LeftInverse (shrink N d) (expand N d) :=
  fun _ ↦ inv_smul_smul₀ (by positivity : Real.sqrt N ≠ 0) _

theorem expand_sheared {N : ℕ} (hN : 0 < N) (s : ℝ) (α : Measure (VectorD d)) :
    MeasurePreserving (expand N d) ((α.map (shrink N d)).map (shear s)) (α.map (shear s)) := by
  refine ⟨(expand N d).continuous.measurable,?_⟩
  rw [Measure.map_map (expand N d).continuous.measurable (Haar.shear_measurable s),
    Measure.map_map ((expand N d).continuous.measurable.comp (Haar.shear_measurable s))
      (shrink N d).continuous.measurable]
  refine congrArg (Measure.map · α) ?_
  funext x i
  change Real.sqrt N * ((Real.sqrt N)⁻¹ * x i + s * ∑ j, (Real.sqrt N)⁻¹ * x j) =
    x i + s * ∑ j, x j
  rw [← mul_sum]
  field_simp

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d}

def BrownianMesh.normalized (hB : BrownianMesh X (P : Measure Ω) B)
    (hm : m+1 = 2^k) (s : ℝ) :
    GridCoding B m s (Haar.Idx k) (unitLaw B) ((unitLaw B).map (shear s)) := by
  have h := hB.unit_centered.linear (shrink (m+1) d)
  let _ : IsGaussian ((unitLaw B).map (shrink (m+1) d)) := h.gaussian
  let _ : IsGaussian (((unitLaw B).map (shrink (m+1) d)).map (shear s)) :=
    (h.sheared s).gaussian
  let _ : IsGaussian ((unitLaw B).map (shear s)) := (hB.unit_centered.sheared s).gaussian
  exact (hB.haar hm s).change ⟨(shrink (m+1) d).continuous.measurable,rfl⟩
    (expand_sheared (Nat.succ_pos m) s (unitLaw B)) (shrink_expand (Nat.succ_pos m))

theorem WalkIID.gap_comparison (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) {G : Set (VectorD d)} {c : ℝ≥0}
    (hg : MeasurableSet G) (hc : c < 1)
    (hdom : c • ((unitLaw B).map (shear s)).restrict G ≤ unitLaw B)
    (hsize : ((k:ℝ)+1)*(1-(c:ℝ)) ≤ 1/2)
    {u : ℕ} (hm : m+1 = 2^k) (hu : 0 < u)
    {D a g : ℝ} (ha : 0 < a) (hs : 0 < s) (hd : 0 ≤ D)
    (hcut : 2 * traceVariance X (P : Measure Ω) ≤ ((m:ℝ)+1) * a^2)
    (hgap : g ≤ s*(D-2*(6*a)*((d:ℝ)+1))-2*(6*a))
    (hr : 2 * returnMass (m+1) (2*D) (gridWord (Nat.succ_pos m))
      (B : Measure (WalkPath d)) ≤ u) (j : ℕ) :
    cellMean (m+1) B ≤ 2*((j*u:ℕ):ℝ)*gapMean B m g + (
      ((m:ℝ)+1) * ((unitLaw B).map (shear s)).real Gᶜ +
      2 * (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real (endpointLarge m a) +
      ((m:ℝ)+1) * (1/2:ℝ)^j) * ((m:ℝ)+1) := by
  let _ : IsGaussian ((unitLaw B).map (shear s)) := (hB.unit_centered.sheared s).gaussian
  have hh (i : ℕ) (_hi : i < m+1) :
      (((hB.normalized hm s).support i).card:ℝ)*(1-(c:ℝ)) ≤ 1/2 := by
    have hx : (c:ℝ) < 1 := by exact_mod_cast hc
    have hy : (((hB.normalized hm s).support i).card:ℝ) ≤ k+1 := by
      exact_mod_cast Haar.supports_size k i
    exact (mul_le_mul_of_nonneg_right hy (by linarith : 0 ≤ 1-(c:ℝ))).trans hsize
  have hr' := (hB.normalized hm s).comparison hg hc hdom hh h hB hm hu ha hs hd hcut hgap hr j
  rwa [show Fintype.card (Haar.Idx k) = m+1 from (Fintype.card_fin _).trans hm.symm,
    Nat.cast_succ] at hr'

#print axioms WalkIID.gap_comparison
end
end KiwiLean.P5d
