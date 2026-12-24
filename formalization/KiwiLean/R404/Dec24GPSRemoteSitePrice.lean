import KiwiLean.R404.Dec24GPSExteriorBlockMass
import KiwiLean.R404.Dec24GPSRemoteEvents

/-! For every event visible from outside a buffer, the unconditioned
fine wired occupation has the coarse box-hit probability times a
reference (conditional) occupation coefficient, within relative error
that includes both the distant hit price and the microscopic arm price. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Real MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal BigOperators Classical

theorem exterior_remote_site_price {p c ℓ : ℝ} (rs : AttachmentRSW p) (search : AnnularSearchRSW c)
    (env : AnnularExteriorGeometry) (lp : 1≤ℓ) {b m : ℕ} (minB : 5≤b)
    (target : disk (100*ℓ) ⊆ boxAround 0 b) {z : Site} (near : z ∈ disk ℓ)
    {U V : Set Site} (u : Domain U) (v : Domain V)
    (inU : boxAround 0 (b*1024^m) ⊆ U) (inV : boxAround 0 (b*1024^m) ⊆ V)
    {ν : Measure Config} (reference : ExteriorLaw V (100*ℓ) (b*1024^m) ν)
    (keep : Set (exteriorCoordinates U (b*1024^m) → Bool)) :
    let E := reach U (100*ℓ)
    let B := project (exteriorCoordinates U (b*1024^m)) ⁻¹' keep
    let a := ν.real (occupiedSites V {z})
    |(siteLaw critical).real (occupiedSites U {z} ∩ B) - a*(siteLaw critical).real (E∩B)| ≤
      ((circuitFailureFactor p c)^m * diskProb (49*ℓ)) * (siteLaw critical).real (E∩B) := by
  let L := 100*ℓ
  let E := reach U L
  let D := exteriorCoordinates U (b*1024^m)
  let : Finite D := (finite_exteriorCoordinates u.1 _).to_subtype
  let : Fintype {g : D→Bool // g∈keep} := Fintype.ofFinite _
  let A (g : {g : D→Bool // g∈keep}) := recordAtom D g.1
  have B : project D ⁻¹' keep = ⋃g,A g := by
    ext w
    change project D w∈keep ↔ _
    constructor
    · exact fun h => mem_iUnion.mpr ⟨⟨project D w,h⟩,rfl⟩
    · intro h
      obtain ⟨g,hg⟩ := mem_iUnion.mp h
      change project D w = g.1 at hg
      exact hg.symm ▸ g.2
  have e := reach_measurable u.1 L
  have sub : occupiedSites U {z} ⊆ E := fun w h =>
    ⟨z,h z (mem_singleton z),(show euclideanRadius z≤ℓ from near).trans (by dsimp [L];linarith only [lp])⟩
  have da : Pairwise (fun i j => Disjoint (A i) (A j)) := fun i j ne =>
    disjoint_recordAtom (fun h => ne (Subtype.ext h))
  have hm (i) : MeasurableSet (A i) := (recordAtom_local D i.1).measurableSet (finite_exteriorCoordinates u.1 _)
  have every (i : {g : D→Bool // g∈keep}) (pos : siteLaw critical (E∩A i)≠0) :
      |((siteLaw critical)[|E∩A i]).real (occupiedSites U {z}) - ν.real (occupiedSites V {z})| ≤
          (circuitFailureFactor p c)^m * diskProb (49*ℓ) := by
    have old : ExteriorLaw U L (b*1024^m) ((siteLaw critical)[|E∩A i]) := by
      exact ⟨i.1,pos,(cond_cond_eq_cond_inter e (hm i) (siteLaw critical)).symm⟩
    have H := exterior_occupied_sites_mixing rs search env lp minB target {z} (Set.singleton_subset_iff.mpr near)
      u v inU inV old reference
    have K : freshSites (49*ℓ) {z}=freshArm (49*ℓ) z := by ext w; simp [freshSites]
    rwa [K,freshArm_probability] at H
  have all := finite_remote_event_price (siteLaw critical) (occupiedSites_measurable u.1 {z})
    e sub A hm da every
  change |(siteLaw critical).real (occupiedSites U {z} ∩ (project D ⁻¹' keep)) -
    ν.real (occupiedSites V {z}) * (siteLaw critical).real (E∩(project D ⁻¹' keep))| ≤ _
  rw [B]
  exact all

#print axioms exterior_remote_site_price
end KiwiLean.R404.GPSOccupation
end
