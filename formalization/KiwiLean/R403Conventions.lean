import KiwiLean.R403RieszPolytopality

/-!
# R403: the manuscript's frequency and boundary conventions

The analytic construction uses angular frequencies and the interior.
Here the set of frequencies is rescaled by a genuine bijection, not by
changing the basis property, and the domain is the whole closed body.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal lp Real Classical
noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {K : Set E}

/-- A countable set of real frequencies and a bounded synthesis isomorphism
onto L² of the body itself, with exponentials exp(2πi⟪λ,x⟫). -/
def HasExponentialRieszBasis (K : Set E) : Prop :=
  ∃ Λ : Set E, Λ.Countable ∧ ∃ S : ℓ²(Λ, ℂ) ≃L[ℂ] Lp ℂ 2 (volume.restrict K),
    ∀ i : Λ, ⇑(S (impulse i)) =ᵐ[volume.restrict K]
      fun x ↦ Complex.exp (2 * (π : ℂ) * Complex.I * ↑(inner ℝ (i : E) x))

open Transfer

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma rieszWave_scale (t x : E) :
    rieszWave (scale t) x = Complex.exp (2 * (π : ℂ) * Complex.I * ↑(inner ℝ t x)) := by
  simp only [rieszWave, scale, real_inner_smul_left, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  ring

/-- The factor 2π is exactly a reindexing of the sequence space. -/
theorem hasExponentialRieszBasis_iff_angular :
    HasExponentialRieszBasis K ↔ HasExponentialBasis (volume.restrict K) := by
  constructor
  · rintro ⟨Λ, hΛ, S, hs⟩
    have : Countable Λ := hΛ
    have h : Synthesizes S.toContinuousLinearMap (fun i : Λ ↦ scale (i : E)) := by
      intro i
      filter_upwards [hs i] with x hx
      exact hx.trans (rieszWave_scale _ _).symm
    exact h.hasExponentialBasis
  · rintro ⟨Λ, hΛ, S, hs⟩
    let t := fun i : Λ ↦ unscale (i : E)
    have ht : Function.Injective t := by
      intro i j hij
      apply Subtype.ext
      simpa only [t, scale_unscale] using congrArg scale hij
    let e := Equiv.ofInjective t ht
    have : Countable Λ := hΛ
    refine ⟨range t, countable_range t, (Riesz.reindex e).trans S, ?_⟩
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    change ⇑(S (Riesz.pull e e.injective (impulse (e i)))) =ᵐ[volume.restrict K]
      fun x ↦ Complex.exp (2 * (π : ℂ) * Complex.I * ↑(inner ℝ (t i) x))
    rw [Riesz.pull_impulse]
    filter_upwards [hs i] with x hx
    rw [← rieszWave_scale, show scale (t i) = (i : E) from scale_unscale _]
    exact hx

/-- On a convex body the original formulation agrees exactly with the
angular, open-domain input of the stationary comparison. -/
theorem hasExponentialRieszBasis_iff (hK : Convex ℝ K) :
    HasExponentialRieszBasis K ↔ HasExponentialBasis (volume.restrict (interior K)) := by
  have he : (volume : Measure E).restrict K = volume.restrict (interior K) := by
    apply Measure.restrict_congr_set
    filter_upwards [show ∀ᵐ x ∂(volume : Measure E), x ∉ frontier K from
      by simpa only [ae_iff, not_not, ofPred_mem_eq] using hK.addHaar_frontier volume] with x hx
    exact propext ⟨fun h ↦ by
      by_contra hn
      exact hx ⟨subset_closure h, hn⟩, fun h ↦ interior_subset h⟩
  rw [← he, hasExponentialRieszBasis_iff_angular]

theorem HasExponentialRieszBasis.polytope (h : HasExponentialRieszBasis K)
    (hc : IsCompact K) (hK : Convex ℝ K) (ho : (interior K).Nonempty) :
    ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K :=
  polytope_of_riesz hc hK ho ((hasExponentialRieszBasis_iff hK).mp h)

theorem HasExponentialRieszBasis.paired_support (h : HasExponentialRieszBasis K)
    (hc : IsCompact K) (hK : Convex ℝ K) (ho : (interior K).Nonempty)
    {f : E →L[ℝ] ℝ} {p : E} (hf : ∃ d, 0 < f d) (hp : p ∈ K)
    (hl : ∀ y ∈ K, f p ≤ f y) (hpatch : Patch K f p) :
    ∃ r ∈ K, f p < f r ∧ (∀ y ∈ K, f y ≤ f r) ∧ Patch K f r :=
  paired_support_of_riesz hc hK ho ((hasExponentialRieszBasis_iff hK).mp h) hf hp hl hpatch

#print axioms hasExponentialRieszBasis_iff
#print axioms HasExponentialRieszBasis.polytope
#print axioms HasExponentialRieszBasis.paired_support

end KiwiLean.R403
