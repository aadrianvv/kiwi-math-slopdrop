import KiwiLean.R404.Dec24GPSRemoteSitePrice

/-! Average over every possible reference exterior. The coefficient is
the usual conditional one-site occupation of the reference domain, so
the relation does not depend on choosing favourable reference colours. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Real MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal BigOperators Classical

private theorem scale_average {r a d : ℝ} (pos : 0<d) :
    |a-r/d| * d=|r-a*d| := by
  calc
    |a-r/d| * d = |a-r/d| * |d| := by rw [abs_of_pos pos]
    _ = |(a-r/d)*d| := (abs_mul _ _).symm
    _ = |r-a*d| := by rw [sub_mul, div_mul_cancel₀ _ pos.ne', abs_sub_comm]

theorem remote_site_reference_domain {p c ℓ : ℝ} (rs : AttachmentRSW p) (search : AnnularSearchRSW c)
    (env : AnnularExteriorGeometry) (lp : 1≤ℓ) {b m : ℕ} (minB : 5≤b)
    (target : disk (100*ℓ) ⊆ boxAround 0 b) {z : Site} (near : z ∈ disk ℓ)
    {U V : Set Site} (u : Domain U) (v : Domain V)
    (inU : boxAround 0 (b*1024^m) ⊆ U) (inV : boxAround 0 (b*1024^m) ⊆ V)
    (keep : Set (exteriorCoordinates U (b*1024^m) → Bool)) :
    let E := reach U (100*ℓ)
    let B := project (exteriorCoordinates U (b*1024^m)) ⁻¹' keep
    let a := (reachLaw V (100*ℓ)).real (occupiedSites V {z})
    |(siteLaw critical).real (occupiedSites U {z} ∩ B) - a*(siteLaw critical).real (E∩B)| ≤
      ((circuitFailureFactor p c)^m * diskProb (49*ℓ)) * (siteLaw critical).real (E∩B) := by
  let L := 100*ℓ
  let n := b*1024^m
  let E := reach U L
  let B := project (exteriorCoordinates U n) ⁻¹' keep
  let h := (siteLaw critical).real (occupiedSites U {z}∩B)
  let d := (siteLaw critical).real (E∩B)
  let ε := (circuitFailureFactor p c)^m * diskProb (49*ℓ)
  let ν := reachLaw V L
  let H := occupiedSites V {z}
  have sub : occupiedSites U {z} ⊆ E := fun w hw =>
    ⟨z,hw z (mem_singleton z),(show euclideanRadius z≤ℓ from near).trans (by dsimp [L];linarith only [lp])⟩
  change |h-ν.real H*d|≤ε*d
  have hn : 0≤h := measureReal_nonneg
  have dn : 0≤d := measureReal_nonneg
  have hd : h≤d := measureReal_mono (inter_subset_inter_left _ sub)
  by_cases dz : d=0
  · rw [show h=0 from le_antisymm (hd.trans dz.le) hn,dz]
    simp
  have pos := lt_of_le_of_ne dn (Ne.symm dz)
  let D := exteriorCoordinates V n
  let : Finite D := (finite_exteriorCoordinates v.1 n).to_subtype
  let : Fintype (D→Bool) := Fintype.ofFinite _
  let A (g : D→Bool) := recordAtom D g
  have hit := reach_pos v (show 0≤L by dsimp [L];linarith only [lp])
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure
    (ENNReal.toReal_pos_iff.mp hit).1.ne'
  have local_bound (g : D→Bool) (nonzero : ν (univ∩A g)≠0) :
      |(ν[|univ∩A g]).real H-h/d|≤ε := by
    rw [univ_inter] at nonzero ⊢
    have old : ExteriorLaw V L n (ν[|A g]) := by
      refine ⟨g,?_,rfl⟩
      change reachLaw V L (recordAtom D g)≠0 at nonzero
      rw [reachLaw,cond_apply (reach_measurable v.1 L)] at nonzero
      exact (mul_ne_zero_iff.mp nonzero).2
    have price := exterior_remote_site_price rs search env lp minB target near u v inU inV old keep
    apply (mul_le_mul_iff_left₀ pos).mp
    rw [scale_average pos]
    exact price
  have mid := finite_remote_event_price ν (occupiedSites_measurable v.1 {z})
    MeasurableSet.univ (subset_univ H) A (fun g => (recordAtom_local D g).measurableSet
    (finite_exteriorCoordinates v.1 n)) disjoint_recordAtom local_bound
  have cover : (⋃g,A g)=univ := iUnion_recordAtom D
  rw [cover,inter_univ,inter_univ,probReal_univ,mul_one,mul_one] at mid
  rw [←scale_average pos]
  exact mul_le_mul_of_nonneg_right mid dn

#print axioms remote_site_reference_domain
end KiwiLean.R404.GPSOccupation
end
