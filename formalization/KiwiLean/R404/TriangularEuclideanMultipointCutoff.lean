import KiwiLean.R404.TriangularMultipointCutoff
import KiwiLean.R404.TriangularVolumeTupleExpansion
import KiwiLean.R404.TriangularEuclideanDisk

/-! R404 PROOF §3: instantiate both exact cutoff comparisons with
literal Euclidean disks in the equilateral embedding at mesh 1/R.
The site cutoff is the complement of the existing actual origin arm,
not a new radius convention or independent target approximation. -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace KiwiLean.R404.Triangular

abbrev PhysicalPlane := EuclideanSpace ℝ (Fin 2)

def scaledEquilateral (R : ℝ) (s : Site) : PhysicalPlane := R⁻¹ • equilateral s

def locatedDisk (R : ℝ) (z : PhysicalPlane) (r : ℝ) : Set Site :=
  {s | dist (scaledEquilateral R s) z ≤ r}

def locatedExterior (R : ℝ) (z : PhysicalPlane) (r : ℝ) : Set Site :=
  {s | r ≤ dist (scaledEquilateral R s) z}

theorem locatedDisk_disjoint {R r r' : ℝ} {a b : PhysicalPlane} (h : r+r' < dist a b) :
    Disjoint (locatedDisk R a r) (locatedDisk R b r') := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have ht := dist_triangle a (scaledEquilateral R x) b
  rw [dist_comm a (scaledEquilateral R x)] at ht
  change dist (scaledEquilateral R x) a ≤ r at hx
  change dist (scaledEquilateral R x) b ≤ r' at hy
  linarith

theorem locatedDisk_disjoint_exterior {R r K : ℝ} {a b : PhysicalPlane}
    (h : dist a b + r < K) :
    Disjoint (locatedDisk R a r) (locatedExterior R b K) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have ht := dist_triangle (scaledEquilateral R x) a b
  change dist (scaledEquilateral R x) a ≤ r at hx
  change K ≤ dist (scaledEquilateral R x) b at hy
  linarith

theorem mem_locatedExterior_origin_iff {R K : ℝ} (hR : 0 < R) (s : Site) :
    s ∈ locatedExterior R 0 K ↔ K*R ≤ euclideanRadius s := by
  change K ≤ dist (R⁻¹ • equilateral s) 0 ↔ _
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),
    ← div_eq_inv_mul,le_div_iff₀ hR]
  rfl

theorem pointCutoff_origin_iff_jointOrigin_not_euclideanArm {ι : Type*}
    (x : ι → Site) (o : ι) (h0 : x o = 0) {R K : ℝ} (hR : 0 < R) (ω : Config) :
    PointCutoff ω x o (locatedExterior R 0 K) ↔
      ω ∈ jointOrigin x ∧ ¬EuclideanArm (K*R) ω := by
  have hOut : OpenBetween ω {x o} (locatedExterior R 0 K) ↔ EuclideanArm (K*R) ω := by
    constructor
    · rintro ⟨a,ha,b,hb,hw⟩
      have ha0 : a = x o := Set.mem_singleton_iff.mp ha
      rw [ha0,h0] at hw
      exact ⟨b,mem_originCluster_iff_walk.mpr hw,(mem_locatedExterior_origin_iff hR b).mp hb⟩
    · rintro ⟨b,hb,hfar⟩
      refine ⟨x o,Set.mem_singleton _,b,(mem_locatedExterior_origin_iff hR b).mpr hfar,?_⟩
      rw [h0]
      exact mem_originCluster_iff_walk.mp hb
  simp only [PointCutoff,hOut,jointOrigin,mem_ofPred_eq,mem_originCluster_iff_walk]
  rw [h0]

namespace MultipointCircuits

variable {ι : Type*} (G : MultipointCircuits ι)

/-- Actual H of §3 equals the literal disk event if each rounded
vertex reaches b and open annular circuits wrap the entire δ-disks.
The larger containing disks fit strictly inside b and the cutoff. -/
theorem jointOrigin_cutoff_iff_euclideanDiskProxy {ω : Config}
    (hω : G.RimsOpen ω) {R δ b b' K : ℝ} (hR : 0 < R) (z : ι → PhysicalPlane)
    (o : ι) (h0 : G.center o = 0) (hz0 : z o = 0)
    (hδ : ∀ i, G.center i ∈ locatedDisk R (z i) δ)
    (hInside : ∀ i, locatedDisk R (z i) δ ⊆ G.inside i)
    (hZones : ∀ i, G.zone i ⊆ locatedDisk R (z i) b')
    (hsmall : b' < b) (hCut : b' < K)
    (hArm : ∀ i, OpenBetween ω {G.center i} (locatedExterior R (z i) b)) :
    (ω ∈ jointOrigin G.center ∧ ¬EuclideanArm (K*R) ω) ↔
      DiskCutoffProxy ω (fun i => locatedDisk R (z i) δ) o (locatedExterior R 0 K) := by
  have hFrom (i : ι) : OpenBetween ω {G.center i} (G.zone i)ᶜ := by
    obtain ⟨x,hx,y,hy,hw⟩ := hArm i
    refine ⟨x,hx,y,?_,hw⟩
    intro hyZ
    have hh := hZones i hyZ
    change dist (scaledEquilateral R y) (z i) ≤ b' at hh
    change b ≤ dist (scaledEquilateral R y) (z i) at hy
    linarith
  have hF : Disjoint (locatedExterior R 0 K) (G.zone o) := by
    refine ((locatedDisk_disjoint_exterior (R := R) (a := z o) (b := 0) (r := b')
      (show dist (z o) 0 + b' < K by simpa [hz0] using hCut)).symm).mono Subset.rfl (hZones o)
  exact (pointCutoff_origin_iff_jointOrigin_not_euclideanArm G.center o h0 hR ω).symm.trans
    (G.pointCutoff_iff_diskCutoffProxy hω hδ hInside hFrom o hF)

/-- Actual H_δ is identical under coupling with common open circuits
strictly inside the respective δ-disks and exterior color agreement.
All marked disks stay clear of the cutoff target. -/
theorem euclideanDiskProxy_congr_of_common_rims {ω ω' : Config}
    (hω : G.RimsOpen ω) (hω' : G.RimsOpen ω') (he : Set.EqOn ω ω' G.visible)
    {R δ K : ℝ} (z : ι → PhysicalPlane) (o : ι)
    (hZones : ∀ i, G.zone i ⊆ locatedDisk R (z i) δ)
    (hDis : Pairwise fun i j => δ+δ < dist (z i) (z j))
    (hFar : ∀ i, dist (z i) 0 + δ < K) :
    DiskCutoffProxy ω (fun i => locatedDisk R (z i) δ) o (locatedExterior R 0 K) ↔
    DiskCutoffProxy ω' (fun i => locatedDisk R (z i) δ) o (locatedExterior R 0 K) :=
  G.diskCutoffProxy_congr_of_common_rims hω hω' he hZones
    (fun _ _ hij => locatedDisk_disjoint (hDis hij)) o
    (fun i => ((locatedDisk_disjoint_exterior (hFar i)).symm).mono Subset.rfl (hZones i))

end MultipointCircuits

#print axioms pointCutoff_origin_iff_jointOrigin_not_euclideanArm
#print axioms MultipointCircuits.jointOrigin_cutoff_iff_euclideanDiskProxy
#print axioms MultipointCircuits.euclideanDiskProxy_congr_of_common_rims

end KiwiLean.R404.Triangular
