import KiwiLean.R404.Dec24GPSExteriorConditional
import KiwiLean.R404.Dec24GPSExteriorRefresh
import KiwiLean.R404.Dec24GPSRelativeBlockMean

/-! The quantitative far-block estimate needed in the coarse area
construction, even after conditioning on any positive-mass exterior
colour record. The microscopic error retains the one-arm factor. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Real MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal BigOperators Classical

theorem exterior_occupied_sites_mixing {p c ℓ : ℝ} (rs : AttachmentRSW p) (search : AnnularSearchRSW c)
    (env : AnnularExteriorGeometry) (lp : 1≤ℓ) {b m : ℕ} (minB : 5≤b)
    (target : disk (100*ℓ) ⊆ boxAround 0 b) (A : Set Site) (near : A ⊆ disk ℓ)
    {U V : Set Site} (u : Domain U) (v : Domain V)
    (inU : boxAround 0 (b*1024^m) ⊆ U) (inV : boxAround 0 (b*1024^m) ⊆ V)
    {μ ν : Measure Config} (one : ExteriorLaw U (100*ℓ) (b*1024^m) μ)
    (two : ExteriorLaw V (100*ℓ) (b*1024^m) ν) :
    |μ.real (occupiedSites U A) - ν.real (occupiedSites V A)| ≤
      (circuitFailureFactor p c)^m * (siteLaw critical).real (freshSites (49*ℓ) A) := by
  have sm : inner ℓ ⊆ boxAround 0 b := fun _ h => target
    ((show _ ≤ 50*ℓ+1 from h).trans (show 50*ℓ+1 ≤ 100*ℓ by linarith only [lp]))
  have grow : b≤b*1024^m := by
    refine le_mul_of_one_le_right (Nat.zero_le _) ?_
    exact Nat.one_le_pow m 1024 (by decide)
  have incl : inner ℓ ⊆ boxAround 0 (b*1024^m) := fun _ h =>
    mem_boxAround_zero.mpr ((mem_boxAround_zero.mp (sm h)).trans grow)
  obtain ⟨J,prob,left,right,bad⟩ := exterior_record_coupling rs search env (by linarith only [lp])
    minB target sm u v inU inV one two
  let : IsProbabilityMeasure J := prob
  have H := relative_occupation_of_shared_coupling u.1 v.1 lp (incl.trans inU) (incl.trans inV) near
    (refreshed_exterior_marginal u.1 lp one incl left) (refreshed_exterior_marginal v.1 lp two incl right)
    (fun p h => sharedCircuit_of_notMem_sharedFailure (z:=p) h)
  exact H.trans (mul_le_mul_of_nonneg_right bad measureReal_nonneg)

theorem exterior_block_mass_mixing {p c ℓ : ℝ} (rs : AttachmentRSW p) (search : AnnularSearchRSW c)
    (env : AnnularExteriorGeometry) (lp : 1≤ℓ) {b m : ℕ} (minB : 5≤b)
    (target : disk (100*ℓ) ⊆ boxAround 0 b) (W : Finset Site) (near : ∀z∈W,z∈disk ℓ)
    {U V : Set Site} (u : Domain U) (v : Domain V)
    (inU : boxAround 0 (b*1024^m) ⊆ U) (inV : boxAround 0 (b*1024^m) ⊆ V)
    {μ ν : Measure Config} (one : ExteriorLaw U (100*ℓ) (b*1024^m) μ)
    (two : ExteriorLaw V (100*ℓ) (b*1024^m) ν)
    (f : Site→ℝ) (nn : ∀z∈W,0≤f z) :
    |(∫w,occupiedMass U W f w ∂μ) - (∫w,occupiedMass V W f w ∂ν)| ≤
      (circuitFailureFactor p c)^m * diskProb (49*ℓ) * ∑z∈W, f z := by
  let : IsProbabilityMeasure μ := exterior_record_is_probability u.1 one
  let : IsProbabilityMeasure ν := exterior_record_is_probability v.1 two
  rw [occupiedMass_expectation _ u.1,occupiedMass_expectation _ v.1,←Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun z hz => ?_))
  rw [←sub_mul,abs_mul,abs_of_nonneg (nn z hz)]
  apply mul_le_mul_of_nonneg_right _ (nn z hz)
  have K : freshSites (49*ℓ) {z} = freshArm (49*ℓ) z := by ext w; simp [freshSites]
  have H := exterior_occupied_sites_mixing rs search env lp minB target {z}
    (Set.singleton_subset_iff.mpr (near z hz)) u v inU inV one two
  rwa [K,freshArm_probability] at H

#print axioms exterior_block_mass_mixing
end KiwiLean.R404.GPSOccupation
end
