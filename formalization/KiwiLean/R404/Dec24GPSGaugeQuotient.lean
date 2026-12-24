import KiwiLean.R404.Dec24GPSOrderExact
import KiwiLean.R404.Dec24SeparatedHereditaryState
/-! Zero GPS distance is precisely topological indistinguishability, and
quotienting the test space by it preserves every hereditary observation
and the whole probability state space up to homeomorphism. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set Topology SeparationQuotient GPSHereditary GPSQuad
variable {X:Type*} [MetricSpace X]
theorem within_symm {F G:BoundaryTest X}{r:ℝ}(h:within F G r) : within G F r := by
  obtain ⟨a,close⟩:=h
  have corners (i j:Bool):a.homeo.symm (corner i j)=corner i j :=
    a.homeo.injective ((a.homeo.apply_symm_apply _).trans (a.fixes i j).symm)
  refine ⟨ofCornerFixed a.homeo.symm corners,fun z hz=>?_⟩
  have t : a.homeo.symm z ∈ frame := frame_preimage a.homeo ((a.homeo.apply_symm_apply z).symm ▸ hz)
  change dist (G.raw.val z) (F.raw.val (a.homeo.symm z)) < r
  rw [dist_comm]
  simpa only [a.homeo.apply_symm_apply] using close _ t

theorem gauge_nonneg (F G:BoundaryTest X) : 0 ≤ gauge F G := by
  apply le_ciInf
  intro h;obtain ⟨z,_,e⟩ := (errors_max F G h).1
  change 0 ≤ sSup (errors F G h)
  rw [←e];exact dist_nonneg

theorem mk_eq_iff_gauge_zero (F G:BoundaryTest X) : mk F=mk G ↔ gauge F G=0 := by
  rw [mk_eq_mk,inseparable_iff_forall_isOpen]
  constructor
  · intro same
    apply le_antisymm _ (gauge_nonneg F G)
    by_contra! p
    exact (lt_irrefl _ : ¬ gauge F G < gauge F G) ((within_iff_gauge_lt _ _ _).mp
      ((same _ (isOpen_within F (gauge F G))).mp (within_refl _ p)))
  · intro eq U ou
    have fw (r:ℝ)(p:0<r) : within F G r := (within_iff_gauge_lt _ _ _).mpr (by rwa [eq])
    constructor
    · intro u;obtain ⟨r,p,bnd⟩:=ou F u;exact bnd G (fw r p)
    · intro u;obtain ⟨r,p,bnd⟩:=ou G u;exact bnd F (within_symm (fw r p))

def gaugeStrict (F G:BoundaryTest X) : Prop :=
  (F,G)∈interior {p:BoundaryTest X×BoundaryTest X|embeddedOrder p.1.raw p.2.raw}
theorem strict_open : IsOpen {p:BoundaryTest X×BoundaryTest X|gaugeStrict p.1 p.2} := isOpen_interior
abbrev separatedGPSOrder := quotientOrder (@gaugeStrict X _) strict_open
def separatedGPSStates : State (@gaugeStrict X _) ≃ₜ State (separatedGPSOrder (X:=X)) := separatedStateHomeomorph strict_open
#print axioms mk_eq_iff_gauge_zero
#print axioms separatedGPSStates
end KiwiLean.R404.GPSBoundary
