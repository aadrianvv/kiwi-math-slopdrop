import KiwiLean.R404.Dec26MobiusDisk
import KiwiLean.R404.Dec26RecenterGeometry
import KiwiLean.R398.PeelCoordinate

/-! The projection of an independently normalized chart at a new lattice
observer is the old projection followed by its true disk automorphism.
There is one undetermined rotation; it cancels *identically* on a marked
relative chart, for the entire closed room, including both marked tips. -/
namespace KiwiLean.R404.Triangular.Drive.ArcRead.Recenter

open Set Metric Filter KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology
noncomputable section

theorem chart_at_observer {V : Set Site} (p : Site)
    (D : DiskMap V) (E : DiskMap (moved p V)) :
    ∃ c : ℂ, ‖c‖=1 ∧ ∀ z ∈ closure (tileRegion V),
      E.project (z-center p)=c*M (D.project (center p)) (D.project z) := by
  let a := D.project (center p)
  let down := fun z : ℂ => z-center p
  let up := fun z : ℂ => center p+z
  have upV : MapsTo up (tileRegion (moved p V)) (tileRegion V) := by
    intro z h
    rwa [moved_region] at h
  have downV : MapsTo down (tileRegion V) (tileRegion (moved p V)) := by
    intro z hz
    rw [moved_region]
    change center p+(z-center p) ∈ tileRegion V
    simpa only [add_sub_cancel] using hz
  have obs : center p ∈ tileRegion V := by simpa [up] using upV E.origin
  have ap : ‖a‖<1 := mem_ball_zero_iff.mp (D.onto obs)
  have nap : ‖-a‖<1 := by simpa using ap
  let f := E.project ∘ down ∘ D.map ∘ M (-a)
  let g := M a ∘ D.project ∘ up ∘ E.map
  have f_in : MapsTo f (ball 0 1) (ball 0 1) :=
    E.onto.comp (downV.comp (D.into.comp (M_open nap)))
  have g_in : MapsTo g (ball 0 1) (ball 0 1) :=
    (M_open ap).comp (D.onto.comp (upV.comp E.into))
  have df : DiffContOnCl ℂ f (ball 0 1) :=
    E.back.comp ((differentiable_id.sub_const (center p)).diffContOnCl.comp
      (D.regular.comp (M_reg nap) (M_open nap)) (D.into.comp (M_open nap)))
      (downV.comp (D.into.comp (M_open nap)))
  have dg : DifferentiableOn ℂ g (ball 0 1) :=
    (M_reg ap).1.comp (D.back.1.comp ((differentiable_id.const_add (center p)).differentiableOn.comp
      E.regular.1 E.into) (upV.comp E.into)) (D.onto.comp (upV.comp E.into))
  have at0 : M (-a) 0=a := by simp [M]
  have fa : f 0=0 := by
    change E.project (D.map (M (-a) 0)-center p)=0
    rw [at0,show D.map a = center p from D.right (subset_closure obs),sub_self,E.back_zero]
  have ga : g 0=0 := by simp [g,up,E.zero,M,a]
  have canc : LeftInvOn g f (ball 0 1) := by
    intro z hz
    have wz := M_open nap hz
    change M a (D.project (center p + E.map (E.project (D.map (M (-a) z)-center p))))=z
    rw [E.right (subset_closure (downV (D.into wz))),add_sub_cancel,D.left (ball_subset_closedBall wz)]
    simpa using M_inverse nap (ball_subset_closedBall hz)
  obtain ⟨c,unit,global⟩ := rotation_of_leftInverse df dg f_in g_in fa ga canc
  refine ⟨c,unit,?_⟩
  intro z hz
  have hit := global (M_closed ap (D.project_closure hz))
  change E.project (D.map (M (-a) (M a (D.project z)))-center p) = c*M a (D.project z) at hit
  rwa [M_inverse ap (D.project_closure hz),D.right hz] at hit

theorem relative_at_observer {V : Set Site} (p : Site)
    (D : DiskMap V) (E : DiskMap (moved p V)) {b z : ℂ}
    (hb : b ∈ closure (tileRegion V)) (hz : z ∈ closure (tileRegion V)) :
    (E.project (b-center p))⁻¹ * E.project (z-center p) =
      (M (D.project (center p)) (D.project b))⁻¹ *
        M (D.project (center p)) (D.project z) := by
  obtain ⟨c,unit,e⟩ := chart_at_observer p D E
  have cn : c≠0 := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
  rw [e b hb,e z hz,mul_inv_rev,← mul_assoc, mul_assoc _ c⁻¹ c,inv_mul_cancel₀ cn,mul_one]

#print axioms chart_at_observer
#print axioms relative_at_observer
end
end KiwiLean.R404.Triangular.Drive.ArcRead.Recenter
