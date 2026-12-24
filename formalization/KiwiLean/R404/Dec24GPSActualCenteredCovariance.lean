import KiwiLean.R404.Dec24GPSPairedProbes
import KiwiLean.R404.Dec24GPSCenteredResponseAlgebra

/-! The true two-particle centered covariance, in one critical
configuration of one fixed outer wired domain. Neither distant
clusters nor their increasing coarse hit indicators are assumed
independent. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Real MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal

theorem actual_centered_pair {p c : ℝ} (rs : AttachmentRSW p) (search : AnnularSearchRSW c)
    (env : AnnularExteriorGeometry) {U : Set Site} (x y : AreaProbe c U)
    (far : x.Away y.block) (back : y.Away x.block) :
    let μ:=siteLaw critical
    |μ.real (x.particle ∩ y.particle) - x.weight*μ.real (x.boxHit ∩ y.particle) -
       y.weight*μ.real (x.particle ∩ y.boxHit) + x.weight*y.weight*μ.real (x.boxHit ∩ y.boxHit)| ≤
      x.error p*(2+y.error p)*x.arm*y.arm*μ.real (x.boxHit ∩ y.boxHit) := by
  have far' := x.away_mono (singleton_subset_iff.mpr y.site_in_block) far
  have ep:=x.response rs search env far'
  have coarse:=x.response rs search env far
  have other:=y.response rs search env back
  have e : wiredMeets U {y.site}=y.particle := (all_sites_at_singleton _ _).symm
  dsimp only at ep coarse other ⊢
  rw [e] at ep
  change |_ - _*(siteLaw critical).real (x.boxHit∩y.boxHit)| ≤
    _*(siteLaw critical).real (x.boxHit∩y.boxHit) at coarse
  change |(siteLaw critical).real (y.particle∩x.boxHit)-y.weight*(siteLaw critical).real (y.boxHit∩x.boxHit)| ≤
    _*(siteLaw critical).real (y.boxHit∩x.boxHit) at other
  rw [inter_comm y.particle,inter_comm y.boxHit] at other
  exact centered_response_bound measureReal_nonneg measureReal_nonneg y.weight_le
    (x.error_nonneg rs search) measureReal_nonneg ep coarse other

#print axioms actual_centered_pair
end KiwiLean.R404.GPSOccupation
end
