import KiwiLean.R404.Dec24BoundaryScaleTests
import KiwiLean.R404.Dec23GPSStationaryTranslations
/-! Change of origin on the original boundary-gauge test space, not on
a subfamily of parametrizations. Reparametrization and translation commute. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set Filter Topology TopologicalSpace GPSQuad Triangular.GPSPlane

theorem translate_test_cont (u:Plane) : Continuous (changeAmbient (translateAmbient u)) := by
  apply continuous_def.mpr
  intro U op F hf
  obtain ⟨r,rp,read⟩:=op _ hf
  refine ⟨r,rp,?_⟩
  rintro G ⟨h,hh⟩
  apply read (changeAmbient (translateAmbient u) G)
  refine ⟨h,fun z hz=>?_⟩
  change dist (u+F.raw.val z) (u+G.raw.val (h.homeo z)) < r
  simpa only [dist_eq_norm,add_sub_add_left_eq_sub] using hh z hz

def shiftTests (u:Plane) : BoundaryTest Plane ≃ₜ BoundaryTest Plane where
  toFun := changeAmbient (translateAmbient u)
  invFun := changeAmbient (translateAmbient (-u))
  left_inv F := by
    apply ext_test;intro z;change -u+(u+F.raw.val z)=F.raw.val z;abel
  right_inv F := by
    apply ext_test;intro z;change u+(-u+F.raw.val z)=F.raw.val z;abel
  continuous_toFun := translate_test_cont _
  continuous_invFun := translate_test_cont _

theorem orbit_shift_cont (F:BoundaryTest Plane) : Continuous (fun u=>shiftTests u F) :=
  continuous_boundary_of_joint_evaluation _ (continuous_fst.add (F.raw.val.continuous.comp continuous_snd))
theorem inv_orbit_shift_cont (F:BoundaryTest Plane) : Continuous (fun u=>(shiftTests u).symm F) :=
  (orbit_shift_cont F).comp continuous_neg

theorem crossing_translateAmbient {V:Set Plane} (u:Plane)(F:BoundaryTest Plane):
    embeddedCrossed V (changeAmbient (translateAmbient u) F).raw ↔
      embeddedCrossed (translateAmbient u ⁻¹' V) F.raw := by
  rw [embedded_iff_domain,embedded_iff_domain]
  unfold domainCrossed
  apply exists_congr
  intro K
  change (_ ∧ (translateAmbient u ∘ F.raw.val) '' (K:Set StdSquare) ⊆ V ∧ _) ↔ _
  rw [Set.image_comp,Set.image_subset_iff]
theorem order_translateAmbient {F G:BoundaryTest Plane} (u:Plane) (h:embeddedOrder F.raw G.raw) :
    embeddedOrder (shiftTests u F).raw (shiftTests u G).raw := by
  intro V cv
  exact (crossing_translateAmbient u F).mpr (h _ ((crossing_translateAmbient u G).mp cv))
theorem strict_translateAmbient {F G:BoundaryTest Plane} (u:Plane)
    (h:(F,G)∈interior {p:BoundaryTest Plane×BoundaryTest Plane|embeddedOrder p.1.raw p.2.raw}) :
    (shiftTests u F,shiftTests u G)∈interior {p:BoundaryTest Plane×BoundaryTest Plane|embeddedOrder p.1.raw p.2.raw} := by
  let v := (shiftTests u).prodCongr (shiftTests u)
  let A := {p:BoundaryTest Plane×BoundaryTest Plane|embeddedOrder p.1.raw p.2.raw}
  have sub : v '' interior A ⊆ A := by
    rintro p ⟨q,hq,rfl⟩
    exact order_translateAmbient u (interior_subset hq)
  exact interior_maximal sub (v.isOpenMap _ isOpen_interior) (mem_image_of_mem _ h)
#print axioms strict_translateAmbient
#print axioms orbit_shift_cont
end KiwiLean.R404.GPSBoundary
