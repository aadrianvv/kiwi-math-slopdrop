import KiwiLean.R404.Dec24PlanarSquareMaximum
import KiwiLean.R404.Dec24PhysicalRestrictionGraph
/-! Read native chart crossings from any actual embedded-square source
represented up to side-preserving reparametrization. The sufficient
topological data are only continuity of the four compact boundary arcs
(or of their union and the two marked sides), and continuity of native
tests in the source metric.  Nothing about the topology of the interior
parametrizations is assumed. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set TopologicalSpace Topology GPSHereditary GPSQuad
variable {X E : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TopologicalSpace E]
structure SideReadout (rep : E → EmbeddedTest X) where
  left : C(E,Compacts X)
  right : C(E,Compacts X)
  boundary : C(E,Compacts X)
  left_exact : ∀ F, (left F : Set X)=range (fun t:Horiz=>(rep F).val (horizontalEnd false,t))
  right_exact : ∀ F, (right F : Set X)=range (fun t:Horiz=>(rep F).val (horizontalEnd true,t))
  boundary_exact : ∀ F, (boundary F : Set X)=(rep F).val '' frame
variable {rep : E → EmbeddedTest X}
def sideGuard (side : SideReadout rep) (q : Quad X) : Set E := {F |
  (side.left F : Set X) ⊆ {x | (q.chart x).1 < q.left} ∧
  (side.right F : Set X) ⊆ {x | q.right < (q.chart x).1} ∧
  (side.boundary F : Set X) ⊆ {x | |(q.chart x).2| < q.halfWidth}}

omit [T2Space X] [LocallyCompactSpace X] in
theorem sideGuard_open (side : SideReadout rep) (q : Quad X) : IsOpen (sideGuard side q) := by
  apply IsOpen.inter ((Compacts.isOpen_subsets_of_isOpen (isOpen_lt q.chart.continuous.fst continuous_const)).preimage side.left.continuous)
  exact ((Compacts.isOpen_subsets_of_isOpen (isOpen_lt continuous_const q.chart.continuous.fst)).preimage side.right.continuous).inter
    ((Compacts.isOpen_subsets_of_isOpen (isOpen_lt q.chart.continuous.snd.abs continuous_const)).preimage side.boundary.continuous)

omit [T2Space X] [LocallyCompactSpace X] in
theorem sideGuard_iff (side : SideReadout rep) (q : Quad X) (F : E) :
    F ∈ sideGuard side q ↔ hardGuard q (rep F) := by
  change _ ⊆ _ ∧ _ ⊆ _ ∧ _ ⊆ _ ↔ _
  rw [side.left_exact,side.right_exact,side.boundary_exact]
  constructor
  · rintro ⟨hl,hr,hf⟩
    exact ⟨fun t=>hl (mem_range_self t),fun t=>hr (mem_range_self t),
      slab_controlled_by_frame q (rep F) (fun t mt=>hf (mem_image_of_mem _ mt))⟩
  · rintro ⟨hl,hr,hf⟩
    exact ⟨fun _ ⟨z,e⟩=>e ▸ hl z,fun _ ⟨z,e⟩=>e ▸ hr z,fun _ ⟨z,_,e⟩=>e ▸ hf z⟩

def sideMatched (R : E→E→Prop) (rep : E → EmbeddedTest X) : Set (State R × CanonicalState X) :=
  {z | ∃ V : Set X, (∀ F, F ∈ z.1.crossed ↔ embeddedCrossed V (rep F)) ∧ (∀ q, q ∈ z.2.crossed ↔ crossed V q)}

theorem exact_closed_side_read {R : E→E→Prop} (side : SideReadout rep) (embed : Quad X → E)
    (ec : Continuous embed) (picture : ∀ q, rep (embed q) = embeddedTest q)
    {z : State R × CanonicalState X} (matched : z ∈ closure (sideMatched R rep)) (q : Quad X) :
    q ∈ z.2.crossed ↔ embed q ∈ z.1.crossed := by
  apply closure_physical_reads embed ec (sideMatched R rep) _ _ matched q
  · rintro ⟨a,b⟩ ⟨V,full,native⟩ t ht
    exact (full _).mpr ((picture t).symm ▸ (embeddedCrossed_chart V t).mpr ((native t).mp ht))
  · intro easy hard h
    refine ⟨sideGuard side easy,sideGuard_open _ _,(sideGuard_iff _ _ _).mpr ((picture hard).symm ▸ hardGuard_chart h),?_⟩
    rintro ⟨a,b⟩ ⟨V,full,native⟩ ⟨F,near,c⟩
    exact (native _).mpr (hardGuard_pull ((sideGuard_iff _ _ _).mp near) ((full F).mp c))
#print axioms exact_closed_side_read
end KiwiLean.R404.GPSBoundary
