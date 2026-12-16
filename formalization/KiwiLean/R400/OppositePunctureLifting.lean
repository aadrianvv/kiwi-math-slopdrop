import KiwiLean.R400.OppositePunctureFundamentalGroup
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# The whole punctured disk lifts if the two actual lobes close

The calculated two-generator result is now used in the genuine
covering-map lifting criterion. No lift of the entire source is
an input. The desired particular covering must still be supplied;
the only monodromy inputs are the endpoints of the two actual
lifts in that one supplied covering.
-/

namespace KiwiLean.R400.OppositePunctureLifting

open Set Function unitInterval
open scoped Topology
open OppositePairContour OppositePunctureCylinder OppositePunctureFundamentalGroup TwoOpenCoverLoops

noncomputable section

private theorem source_open (a : ℝ) :
    IsOpen {z : ℂ | ‖z‖ < 1 ∧ z ≠ -(a : ℂ) ∧ z ≠ (a : ℂ)} := by
  have disk : IsOpen {z : ℂ | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
  have left : IsOpen (({-(a : ℂ)} : Set ℂ)ᶜ) := isClosed_singleton.isOpen_compl
  have right : IsOpen (({(a : ℂ)} : Set ℂ)ᶜ) := isClosed_singleton.isOpen_compl
  exact disk.inter (left.inter right)

private theorem source_pathConnected {a : ℝ} (ha : 0<a) (fit : 2*a<1) :
    PathConnectedSpace (Source a) := by
  refine ⟨⟨origin ha⟩, fun x y => ?_⟩
  obtain ⟨β, _⟩ := simultaneous_connectors ha fit x
  obtain ⟨γ, _⟩ := simultaneous_connectors ha fit y
  exact ⟨β.symm.trans γ⟩

/-- The exact subgroup on the target side of the lifting criterion. -/
theorem image_group_generated_by_lobes {a : ℝ} (ha : 0<a) (fit : 2*a<1)
    {Y : Type*} [TopologicalSpace Y] (F : C(Source a, Y)) :
    (FundamentalGroup.map F (origin ha)).range =
      Subgroup.closure ({loopClass ((leftLobe ha fit).map F.continuous),
        loopClass ((rightLobe ha fit).map F.continuous)} :
        Set (FundamentalGroup Y (F (origin ha)))) := by
  rw [MonoidHom.range_eq_map, ← opposite_disk_lobes_generate ha fit, MonoidHom.map_closure, Set.image_pair]
  rfl

private theorem closed_lift_class_in_range {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    {k : E → Y} (cov : IsCoveringMap k) {e : E} {y : Y} (he : k e = y)
    (p : Path y y) (closes : cov.liftPath p e (p.source.trans he.symm) 1 = e) :
    loopClass p ∈ (FundamentalGroup.mapOfEq ⟨k, cov.continuous⟩ he).range := by
  let Γ : Path e e := ⟨cov.liftPath p e (p.source.trans he.symm),
    cov.liftPath_zero p e (p.source.trans he.symm), closes⟩
  have project : ((Γ.map cov.continuous).cast he.symm he.symm) = p := by
    apply Path.ext
    funext u
    exact congrFun (cov.liftPath_lifts p e (p.source.trans he.symm)) u
  refine ⟨loopClass Γ, ?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath (((Path.Homotopic.Quotient.mk Γ).map ⟨k,cov.continuous⟩).cast
    he.symm he.symm) = FundamentalGroup.fromPath (.mk p)
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast, project]

/-- Closing the lifts of just these two actual image loops suffices
for the unique lift on the entire punctured unit disk. -/
theorem lift_of_closed_lobes {a : ℝ} (ha : 0<a) (fit : 2*a<1)
    {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    {k : E → Y} (cov : IsCoveringMap k) (F : C(Source a, Y)) (e : E)
    (he : k e = F (origin ha))
    (left : let p := (leftLobe ha fit).map F.continuous
      cov.liftPath p e (p.source.trans he.symm) 1 = e)
    (right : let p := (rightLobe ha fit).map F.continuous
      cov.liftPath p e (p.source.trans he.symm) 1 = e) :
    ∃! G : C(Source a, E), G (origin ha) = e ∧ k ∘ G = F := by
  let _ : PathConnectedSpace (Source a) := source_pathConnected ha fit
  let _ : LocallyPathConnectedSpace (Source a) := (source_open a).locallyPathConnectedSpace
  apply cov.existsUnique_continuousMap_lifts_of_range_le he
  rw [image_group_generated_by_lobes ha fit F, Subgroup.closure_le]
  intro γ small
  rcases Set.mem_insert_iff.mp small with eq | eq
  · rw [eq]
    exact closed_lift_class_in_range cov he _ left
  · rw [Set.mem_singleton_iff.mp eq]
    exact closed_lift_class_in_range cov he _ right

end
end KiwiLean.R400.OppositePunctureLifting
