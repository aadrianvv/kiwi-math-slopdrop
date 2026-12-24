import KiwiLean.R403Generator
import KiwiLean.R403Zonotope

/-! # Exponential Riesz bases on all centrally symmetric planar polygons

We prove the planar sufficiency direction of R403 in full. The
segment induction is inspired by the zonotope theorem of Debernardi
and Lev, but is carried out directly on physical L² spaces using the
forward difference. The theorem below does not assume their theorem,
a stability theorem, or the existence of any Bessel or Riesz system.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Module
open scoped ENNReal lp Classical Topology Pointwise

noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem segment_as_translate (p q : E) :
    segment ℝ p q = {p} + segment ℝ (0:E) (q-p) := by
  rw [segment_eq_image', segment_eq_image', Set.singleton_add, image_image]
  simp only [sub_zero, zero_add]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E}

private theorem segments_basis (hd : finrank ℝ E = 2)
    (n : ℕ) (p q : Fin n → E) (c : E) :
    let A : Set E := {c} + ∑ i, segment ℝ (p i) (q i)
    IsCompact A ∧ Convex ℝ A ∧
      ((interior A).Nonempty → HasExponentialBasis (μ.restrict A)) := by
  induction n generalizing c with
  | zero =>
    let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hd]; norm_num : 0 < finrank ℝ E)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact ⟨isCompact_singleton, convex_singleton _,
      fun h => False.elim (by rw [interior_singleton] at h; exact not_nonempty_empty h)⟩
  | succ n ih =>
    let A : Set E := {c+p 0} + ∑ i : Fin n, segment ℝ (p i.succ) (q i.succ)
    let v := q 0 - p 0
    obtain ⟨ha, hc, hb⟩ := ih (fun i => p i.succ) (fun i => q i.succ) (c + p 0)
    have he : {c} + ∑ i, segment ℝ (p i) (q i) = A + segment ℝ (0:E) v := by
      rw [Fin.sum_univ_succ, segment_as_translate (p 0) (q 0)]
      dsimp only [A, v]
      rw [← add_assoc, ← add_assoc, Set.singleton_add_singleton, add_assoc,
        add_comm (segment ℝ (0:E) _), ← add_assoc]
    dsimp only
    rw [he]
    by_cases hv : v = 0
    · rw [hv, segment_same, singleton_zero, add_zero]
      exact ⟨ha, hc, hb⟩
    have hΩ : IsCompact (A + segment ℝ (0:E) v) := by
      apply ha.add
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    have hconv : Convex ℝ (A + segment ℝ (0:E) v) := hc.add (convex_segment _ _)
    exact ⟨hΩ, hconv, fun hi => Riesz.add_generator μ hd hv ha hc hΩ hconv hi rfl hb⟩

/-- The basis is synthesized by a bounded linear isomorphism from ℓ²
of a countable subset of the original real frequency plane. -/
theorem exponentialBasis_of_planar_zonotope (hd : finrank ℝ E = 2)
    (hi : (interior K).Nonempty) (hz : IsZonotope K) :
    HasExponentialBasis (μ.restrict K) := by
  obtain ⟨n, p, q, rfl⟩ := hz
  have h := segments_basis μ hd n p q 0
  rw [singleton_zero, zero_add] at h
  exact h.2.2 hi

/-- The sufficiency implication for a convex body modeled as a closed set. -/
theorem exponentialBasis_of_centrallySymmetric_polygon (hd : finrank ℝ E = 2)
    (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K)
    (hi : (interior K).Nonempty) (hs : CentrallySymmetric K) :
    HasExponentialBasis (μ.restrict K) :=
  exponentialBasis_of_planar_zonotope μ hd hi (zonotope_of_centrallySymmetric_polygon hd hV hi hs)

/-- Passing to the open interior does not change the restricted Haar measure. -/
theorem restrict_interior_of_convex (hK : IsCompact K) (hc : Convex ℝ K) :
    μ.restrict (interior K) = μ.restrict K := by
  apply Measure.restrict_congr_set
  filter_upwards [(ae_restrict_iff' hK.measurableSet).mp (Riesz.interior_ae μ hc hK)]
    with x hx
  exact propext ⟨fun h => interior_subset h, hx⟩

/-- R403 planar sufficiency for the open domain Ω = interior K. -/
theorem exponentialBasis_interior_of_centrallySymmetric_polygon (hd : finrank ℝ E = 2)
    (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K)
    (hi : (interior K).Nonempty) (hs : CentrallySymmetric K) :
    HasExponentialBasis (μ.restrict (interior K)) := by
  obtain ⟨V, hV, rfl⟩ := hV
  rw [restrict_interior_of_convex μ (hV.isCompact_convexHull ℝ) (convex_convexHull ℝ V)]
  exact exponentialBasis_of_centrallySymmetric_polygon μ hd ⟨V, hV, rfl⟩ hi hs

end KiwiLean.R403

