import KiwiLean.R404.Dec24BoundaryMetricSource
import KiwiLean.R404.Dec24FullEmbeddedColoredState
import KiwiLean.R404.Dec23GPSPhysicalDilation
/-! Genuine spatial dilation of the full GPS domain-test space, with
continuity in each argument verified in its boundary metric. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set Filter Topology TopologicalSpace GPSQuad
open Triangular.GPSPlane
variable {X P:Type*} [MetricSpace X] [TopologicalSpace P]
theorem continuous_boundary_of_joint_evaluation (u:P→BoundaryTest X)
    (ev:Continuous (fun z:P×StdSquare=>(u z.1).raw.val z.2)) : Continuous u := by
  apply continuous_def.mpr
  intro U op
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨r,rp,read⟩:=op (u p) hp
  let V := {s:P|∀ t:StdSquare,dist ((u p).raw.val t) ((u s).raw.val t)<r}
  have cond:IsOpen {z:P×StdSquare|dist ((u p).raw.val z.2) ((u z.1).raw.val z.2)<r} :=
    isOpen_lt (((u p).raw.val.continuous.comp continuous_snd).dist ev) continuous_const
  have H := open_all_moving (k:=fun _:P=>(⊤:Compacts StdSquare)) continuous_const cond
  have v:IsOpen V := by
    convert H using 1
    ext x; exact ⟨fun h t _=>h t,fun h t=>h t (mem_univ t)⟩
  exact ⟨V,(fun s hs=>read _ ⟨identityReparam,fun t _=>hs t⟩),v,fun _=>by simpa only [dist_self] using rp⟩
def changeAmbient {Y:Type*}[TopologicalSpace Y] (h:X≃ₜY) (F:BoundaryTest X) : BoundaryTest Y :=
  ⟨⟨⟨h ∘ F.raw.val,h.continuous.comp F.raw.val.continuous⟩,h.injective.comp F.raw.2⟩⟩
@[ext] theorem ext_test {F G:BoundaryTest X}
    (eq: ∀ z,F.raw.val z=G.raw.val z) : F=G := by
  cases F;cases G;apply congrArg BoundaryTest.mk;apply Subtype.ext;exact ContinuousMap.ext eq
def invFactor (c:Factor) : Factor := ⟨c.val⁻¹,inv_pos.mpr c.2⟩
def mulFactor (c d:Factor) : Factor := ⟨c.val*d.val,mul_pos c.2 d.2⟩
theorem scale_test_cont (c:Factor) : Continuous (changeAmbient (scaleHomeo c)) := by
  apply continuous_def.mpr
  intro U op F hf
  obtain ⟨r,rp,read⟩ := op _ hf
  refine ⟨r/c.val,div_pos rp c.2,?_⟩
  rintro G ⟨h,hh⟩
  apply read (changeAmbient (scaleHomeo c) G)
  refine ⟨h,fun z hz=>?_⟩
  change dist (c.val • F.raw.val z) (c.val • G.raw.val (h.homeo z)) < r
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos c.2,←dist_eq_norm,mul_comm]
  exact (lt_div_iff₀ c.2).mp (hh z hz)
def scaleTests (c:Factor) : BoundaryTest Plane ≃ₜ BoundaryTest Plane where
  toFun := changeAmbient (scaleHomeo c)
  invFun := changeAmbient (scaleHomeo (invFactor c))
  left_inv F := by
    apply ext_test; intro z;change c.val⁻¹ • c.val • (F.raw.val z) = F.raw.val z;rw [inv_smul_smul₀ c.2.ne']
  right_inv F := by
    apply ext_test; intro z;change c.val • c.val⁻¹ • (F.raw.val z) = F.raw.val z;rw [smul_inv_smul₀ c.2.ne']
  continuous_toFun := scale_test_cont _
  continuous_invFun := scale_test_cont _
theorem orbit_test_cont (F:BoundaryTest Plane) : Continuous (fun c=>scaleTests c F) :=
  continuous_boundary_of_joint_evaluation _ (scale_continuous.comp (continuous_fst.prodMk (F.raw.val.continuous.comp continuous_snd)))
theorem inv_orbit_test_cont (F:BoundaryTest Plane) : Continuous (fun c=>(scaleTests c).symm F) :=
  (orbit_test_cont F).comp ((continuous_subtype_val.inv₀ (fun c:Factor=>c.2.ne')).subtype_mk _)

theorem crossing_changeAmbient {V:Set Plane} (c:Factor)(F:BoundaryTest Plane):
    embeddedCrossed V (changeAmbient (scaleHomeo c) F).raw ↔
      embeddedCrossed (scaleHomeo c ⁻¹' V) F.raw := by
  rw [embedded_iff_domain,embedded_iff_domain]
  unfold domainCrossed
  apply exists_congr
  intro K
  change (_ ∧ (scaleHomeo c ∘ F.raw.val) '' (K:Set StdSquare) ⊆ V ∧ _) ↔ _
  rw [Set.image_comp,Set.image_subset_iff]
theorem order_changeAmbient {F G:BoundaryTest Plane} (c:Factor) (h:embeddedOrder F.raw G.raw) :
    embeddedOrder (scaleTests c F).raw (scaleTests c G).raw := by
  intro V cv
  exact (crossing_changeAmbient c F).mpr (h _ ((crossing_changeAmbient c G).mp cv))
theorem strict_changeAmbient {F G:BoundaryTest Plane} (c:Factor)
    (h:(F,G)∈interior {p:BoundaryTest Plane×BoundaryTest Plane|embeddedOrder p.1.raw p.2.raw}) :
    (scaleTests c F,scaleTests c G)∈interior {p:BoundaryTest Plane×BoundaryTest Plane|embeddedOrder p.1.raw p.2.raw} := by
  let v := (scaleTests c).prodCongr (scaleTests c)
  let A := {p:BoundaryTest Plane×BoundaryTest Plane|embeddedOrder p.1.raw p.2.raw}
  have sub : v '' interior A ⊆ A := by
    rintro p ⟨q,hq,rfl⟩
    exact order_changeAmbient c (interior_subset hq)
  exact interior_maximal sub (v.isOpenMap _ isOpen_interior) (mem_image_of_mem _ h)
#print axioms strict_changeAmbient
#print axioms orbit_test_cont
end KiwiLean.R404.GPSBoundary
