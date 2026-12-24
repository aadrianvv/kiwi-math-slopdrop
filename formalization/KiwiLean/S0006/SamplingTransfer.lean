import KiwiLean.S0006.PlaneProb
/-! Change of variables from the product calculation to independent points
in the actual Euclidean body, for both sampled-plane failure events. -/
namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure WithLp
open scoped ENNReal InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
set_option linter.unusedSectionVars false

/-- Uniform probability on T: its restricted Lebesgue measure divided by its mass. -/
noncomputable def uniformIn {X : Type*} [MeasureSpace X] (T : Set X) : Measure X :=
  (volume T)⁻¹ • (volume.restrict T)
noncomputable abbrev ambientUniform (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] :
    Measure (WithLp 2 (ℝ × F)) := uniformIn (hourglass (axis F))

theorem uniform_measurePreserving :
    MeasurePreserving (toLp 2) (uniform F) (ambientUniform F) := by
  let T := hourglass (axis F)
  have hc : (toLp 2) ⁻¹' T = productBody F := Set.ext coord_body
  have hp := WithLp.volume_preserving_toLp ℝ F
  have hr := Measure.restrict_map (μ := (volume : Measure (ℝ × F))) hp.measurable
    (hourglass_closed (axis F)).measurableSet
  change _ = (volume.restrict ((toLp 2) ⁻¹' T)).map (toLp 2) at hr
  rw [hc,hp.map_eq] at hr
  have hv := bad_volume_equiv T (hourglass_closed (axis F)).measurableSet
  rw [hc] at hv
  refine ⟨hp.measurable, ?_⟩
  rw [uniform, Measure.map_smul _ hp.measurable.aemeasurable, sample_mass,
    sampleMeasure, ← hr, hv]
  rfl

instance ambientUniform_probability : IsProbabilityMeasure (ambientUniform F) := by
  constructor
  have h := (uniform_measurePreserving (F := F)).measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
  simpa using h.symm

/-- These events refer to the vectors as actual elements of the ambient
inner-product space; no coordinate conversion is embedded in the definition. -/
def centralFailureFor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : Set X) : Set (X × X) :=
  {pq | ¬ Convex ℝ (T ∩ (Submodule.span ℝ ({pq.1, pq.2} : Set X) : Set X))}
def affineFailureFor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : Set X) : Set (X × X × X) :=
  {pqr | ¬ Convex ℝ (T ∩ (affineSpan ℝ ({pqr.1, pqr.2.1, pqr.2.2} : Set X) : Set X))}
noncomputable abbrev ambientCentralFailure (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :=
  centralFailureFor (hourglass (axis F))
noncomputable abbrev ambientAffineFailure (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :=
  affineFailureFor (hourglass (axis F))

theorem ambient_central_eq :
    (ambientUniform F).prod (ambientUniform F) (ambientCentralFailure F) =
      (uniform F).prod (uniform F) (centralFailure F) := by
  let φ := MeasurableEquiv.toLp 2 (ℝ × F)
  have hφ : MeasurePreserving φ (uniform F) (ambientUniform F) := uniform_measurePreserving
  exact ((hφ.prod hφ).measure_preimage_emb (φ.prodCongr φ).measurableEmbedding (ambientCentralFailure F)).symm

theorem ambient_affine_eq :
    (ambientUniform F).prod ((ambientUniform F).prod (ambientUniform F)) (ambientAffineFailure F) =
      measureTriple F (affineFailure F) := by
  let φ := MeasurableEquiv.toLp 2 (ℝ × F)
  have hφ : MeasurePreserving φ (uniform F) (ambientUniform F) := uniform_measurePreserving
  exact ((hφ.prod (hφ.prod hφ)).measure_preimage_emb
    (φ.prodCongr (φ.prodCongr φ)).measurableEmbedding (ambientAffineFailure F)).symm

theorem ambient_central_probability : (ambientUniform F).prod (ambientUniform F)
    (ambientCentralFailure F) ≤ latP F + latP F + angP F := by
  rw [ambient_central_eq]; exact central_failure_probability
theorem ambient_affine_probability : (ambientUniform F).prod
    ((ambientUniform F).prod (ambientUniform F)) (ambientAffineFailure F) ≤
      latP F + latP F + latP F + angP F + angP F + angP F := by
  rw [ambient_affine_eq]; exact affine_failure_probability

/-- The witness model is a Euclidean space of dimension one plus the
transverse dimension, including when that dimension is zero. -/
theorem coordinate_dimension :
    Module.finrank ℝ (WithLp 2 (ℝ × F)) = Module.finrank ℝ F + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × F)).finrank_eq, Module.finrank_prod, Module.finrank_self, add_comm]

noncomputable def standardEuclidean (n : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n+1)) :=
  ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))).reindex
    (finCongr (by rw [coordinate_dimension, finrank_euclideanSpace_fin]))).repr

end KiwiLean.S0006
#print axioms KiwiLean.S0006.ambient_central_probability
#print axioms KiwiLean.S0006.ambient_affine_probability
