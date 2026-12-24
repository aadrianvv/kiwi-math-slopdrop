import KiwiLean.R400.FixedRecenterCompetitor
import KiwiLean.R400.FixedMarkedResidueDerivation
import KiwiLean.R400.FixedMajorantFromHempel
import KiwiLean.R400.FixedUnivalentExclusion

/-!
# Actual exclusion of a distinct locally univalent minimizer

Ordinary disk automorphisms already force the active geometry.
The exact analytic majorant gives (7), and the *same* L has its
three actual signed residues. Thus Hempel–Jenkins is the only
external inequality in this locally univalent contradiction.
There is no input of singular Schiffer feasibility, critical
localization, supplied residues, or derivative bounds on L.
-/

namespace KiwiLean.R400.FixedLocallyUnivalentMinimizer

open Metric
open FixedMarkedFactorization FixedMajorantFromMarked FixedAnnularSchwarzLift
open FixedMajorantFromHempel FixedRecenterCompetitor FixedMarkedResidueDerivation
open FixedUnivalentExclusion
noncomputable section

def NoBetterCompetitor (R : ℝ) : Prop :=
  ∀ (g : ℂ → ℂ) (a b c : ℂ), MarkedData R g a b c →
    ‖a‖<1 → ‖b‖<1 → ‖c‖<1 → False

theorem no_locally_univalent_distinct_minimizer_from_103 {R : ℝ} {f : ℂ → ℂ}
    {a b c : ℂ} (marks : MarkedData R f a b c)
    (noCriticalPoint : ∀ z ∈ ball (0:ℂ) R, deriv f z ≠ 0)
    (minimum : NoBetterCompetitor R) (comparison : Pointwise103 f) : False := by
  have none : CriticalData false R f 0 := by
    refine ⟨?_,?_,?_⟩
    · intro h
      exact Bool.noConfusion h
    · intro z hz
      simp [noCriticalPoint z hz]
    · intro h
      exact Bool.noConfusion h
  obtain ⟨pole,L,direction,_,la,boundary,majorant⟩ :=
    majorant7_of_marked_data marks none comparison
  have signed := signed_residues_of_boundary_factorization marks la boundary.factorization5
  have geometry := activeGeometry_of_no_better_competitor marks minimum
  exact no_univalent_of_majorant7_and_active_geometry signed.to_univalent
    marks.markA marks.markB marks.markC
    (by simpa only [Bool.false_eq_true,ite_false] using majorant) geometry

theorem no_locally_univalent_distinct_minimizer_from_hempel {R : ℝ} {f : ℂ → ℂ}
    {a b c : ℂ} (marks : MarkedData R f a b c)
    (noCriticalPoint : ∀ z ∈ ball (0:ℂ) R, deriv f z ≠ 0)
    (minimum : NoBetterCompetitor R) (hempel : HempelThetaBound) : False :=
  no_locally_univalent_distinct_minimizer_from_103 marks noCriticalPoint minimum
    (pointwise103_of_hempelTheta marks hempel)

end
end KiwiLean.R400.FixedLocallyUnivalentMinimizer
