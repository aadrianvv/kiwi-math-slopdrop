import KiwiLean.R403LiftedBasis
import KiwiLean.R403PeriodicStep
import KiwiLean.R403PlanarChart
import KiwiLean.R403TileFourier
import Mathlib.Analysis.Convex.Measure
import Mathlib.Tactic.Module

/-! # Lifting an exponential Riesz basis by one segment in a real plane

The fundamental cell is a half-open parallelogram of equal transverse
width and height exactly v. Every interior point of the enlarged body
can move by an integral multiple of v into that cell. Conversely every
point of the cell can move into the enlarged body, since each projected
fibre contains a translate of [0,v]. The two sets therefore have the
same L² space of periodic functions up to equivalent norms.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Module
open scoped ENNReal lp Classical Topology Pointwise

noncomputable section
namespace KiwiLean.R403.Riesz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} {A Ω : Set E}

private theorem tile_bound (e : E ≃L[ℝ] (Bool → ℝ)) (b : Bool → ℝ) :
    ∃ C : Set E, IsCompact C ∧ tile e b ⊆ C := by
  refine ⟨e.symm '' Icc b (b + 1), isCompact_Icc.image e.symm.continuous, ?_⟩
  intro x hx
  refine ⟨e x, ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩, e.symm_apply_apply _⟩

private theorem tile_unique (e : E ≃L[ℝ] (Bool → ℝ)) (b : Bool → ℝ)
    (hv₁ : e v true = 1) (x : E) (hx : x ∈ tile e b)
    (n : ℤ) (hn : x+n • v ∈ tile e b) : n = 0 := by
  have h := hx true
  have h' := hn true
  rw [map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, hv₁] at h'
  exact (existsUnique_add_zsmul_mem_Ioc (show (0:ℝ) < 1 from zero_lt_one)
    (e x true) (b true)).unique h' (by simpa using h)

private theorem move_to_tile (e : E ≃L[ℝ] (Bool → ℝ)) (b : Bool → ℝ)
    (hv₀ : e v false = 0) (hv₁ : e v true = 1)
    (x : E) (hx : e x false ∈ Ioc (b false) (b false + 1)) :
    ∃ n : ℤ, x+n • v ∈ tile e b := by
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ioc
    (show (0:ℝ) < 1 from zero_lt_one) (e x true) (b true)
  refine ⟨n, fun i => ?_⟩
  rw [map_add, map_zsmul, Pi.add_apply, Pi.smul_apply]
  cases i
  · simpa only [hv₀, smul_zero, add_zero] using hx
  · rw [hv₁]
    exact hn

private theorem move_to_body (e : E ≃L[ℝ] (Bool → ℝ)) (b : Bool → ℝ)
    (hv₀ : e v false = 0) (hv₁ : e v true = 1)
    (hproj : ∀ r ∈ Icc (b false) (b false + 1), ∃ x ∈ A, e x false = r)
    (h : Ω = A + segment ℝ (0:E) v)
    (x : E) (hx : x ∈ tile e b) : ∃ n : ℤ, x+n • v ∈ Ω := by
  obtain ⟨y, hy, he⟩ := hproj _ (Ioc_subset_Icc_self (hx false))
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ioc
    (show (0:ℝ) < 1 from zero_lt_one) (e x true - e y true) 0
  let t := e x true - e y true + n • (1:ℝ)
  have ht : t ∈ Icc (0:ℝ) 1 := by simpa [t] using Ioc_subset_Icc_self hn
  refine ⟨n, ?_⟩
  rw [h]
  refine ⟨y, hy, t • v, ?_, ?_⟩
  · rw [segment_eq_image]
    exact ⟨t, ht, by simp⟩
  · apply e.injective
    funext i
    rw [map_add, map_smul, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply,
      Pi.add_apply, Pi.smul_apply]
    cases i
    · simp [hv₀, he]
    · rw [hv₁, smul_eq_mul, mul_one]
      dsimp [t]
      abel

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem interior_ae (hc : Convex ℝ Ω) (hΩ : IsCompact Ω) :
    ∀ᵐ x ∂μ.restrict Ω, x ∈ interior Ω := by
  rw [ae_restrict_iff' hΩ.measurableSet, ae_iff]
  apply measure_mono_null _ (hc.addHaar_frontier μ)
  intro x hx
  rw [frontier, hΩ.isClosed.closure_eq]
  exact ⟨Classical.byContradiction fun h => hx fun h' => (h h').elim,
    fun h => hx fun _ => h⟩

/-- Adjoining a segment to a compact convex planar set preserves
existence of an exponential Riesz basis. The thin starting case
is allowed and supplies the parallelogram base case. -/
theorem add_generator (hd : finrank ℝ E = 2) (hv : v ≠ 0)
    (hA : IsCompact A) (ha : Convex ℝ A)
    (hΩ : IsCompact Ω) (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    (h : Ω = A + segment ℝ (0:E) v)
    (hbase : (interior A).Nonempty → HasExponentialBasis (μ.restrict A)) :
    HasExponentialBasis (μ.restrict Ω) := by
  obtain ⟨e, a, hv₀, hv₁, hproj, hproj'⟩ := adapted_chart hd hv hc hΩ hi h
  let b := fun i : Bool => if i then (0:ℝ) else a
  obtain ⟨C, hC, hsub⟩ := tile_bound e b
  obtain ⟨t, S, hs, ht⟩ := tile_basis μ e b hv₀ hv₁
  have hm₁ : ∀ᵐ x ∂μ.restrict Ω, ∃ n : ℤ, x+n • v ∈ tile e b := by
    filter_upwards [interior_ae μ hc hΩ] with x hx
    exact move_to_tile e b hv₀ hv₁ x (hproj x hx)
  have hm₂ : ∀ᵐ x ∂μ.restrict (tile e b), ∃ n : ℤ, x+n • v ∈ Ω := by
    filter_upwards [ae_restrict_mem (measurable_tile e b)] with x hx
    exact move_to_body e b hv₀ hv₁ hproj' h x hx
  obtain ⟨U, hu, hinj, hker⟩ := periodic_basis hC hΩ hsub Subset.rfl hv
    (measurable_tile e b) hΩ.measurableSet hm₁ hm₂ (tile_unique e b hv₁) hs ht
  have ho := overlap ha h
  apply lift_basis hA hΩ hv (fun x hx => ((ho x).mp hx).1) (fun x hx => ((ho x).mp hx).2)
    hu hinj
  · exact fun f => (step_iff_periodic hA.measurableSet hΩ.measurableSet hc ho f).trans (hker f)
  · by_cases hi' : (interior A).Nonempty
    · exact Or.inr ⟨hi', hbase hi'⟩
    · left
      have hz := ha.addHaar_frontier μ
      rwa [frontier, hA.isClosed.closure_eq, not_nonempty_iff_eq_empty.mp hi', sdiff_empty] at hz

end KiwiLean.R403.Riesz

