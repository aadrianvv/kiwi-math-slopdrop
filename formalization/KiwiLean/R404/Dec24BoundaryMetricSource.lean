import KiwiLean.R404.Dec24BoundaryPhysicalRecords
import KiwiLean.R404.Dec24PlanarSquareMaximum
import Mathlib.Topology.MetricSpace.Thickening
/-! Raw boundary-metric tests.  A radius-ε comparison means that, after
an admissible reparametrization, the sup discrepancy on the boundary is
<ε (equivalently, on this compact boundary, every discrepancy is <ε).
Admissible maps preserve the distinguished sides.  Actual
corner-preserving domain homeomorphisms are treated separately.
No quotient representative is chosen by a convergence proof. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set Metric Topology TopologicalSpace GPSQuad GPSHereditary
def markSide (b : Bool) : Set StdSquare := range (fun t:Horiz=>(horizontalEnd b,t))
theorem side_compact (b : Bool) : IsCompact (markSide b) :=
  isCompact_range (continuous_const.prodMk continuous_id)
theorem frame_closed : IsClosed frame :=
  ((isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const).union
   ((isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const).union
    ((isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).union
     (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const))))
theorem side_in_frame (b : Bool) : markSide b ⊆ frame := by
  rintro _ ⟨t,rfl⟩
  cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

def corner (a b : Bool) : StdSquare := (horizontalEnd a,horizontalEnd b)

structure Admissible where
  homeo : StdSquare ≃ₜ StdSquare
  fixes : ∀ a b,homeo (corner a b)=corner a b
  frame_onto : homeo '' frame = frame
  marked_onto : ∀ b, homeo '' markSide b = markSide b

def identityReparam : Admissible := ⟨Homeomorph.refl _,fun _ _=>rfl,by simp,fun _=>by simp⟩

structure BoundaryTest (X : Type*) [TopologicalSpace X] where
  raw : EmbeddedTest X
variable {X : Type*} [MetricSpace X]
def within (F G : BoundaryTest X) (r : ℝ) : Prop :=
  ∃ h:Admissible, ∀ z∈frame, dist (F.raw.val z) (G.raw.val (h.homeo z)) < r
instance : TopologicalSpace (BoundaryTest X) where
  IsOpen U := ∀ F ∈ U, ∃ r>0, ∀ G, within F G r → G∈U
  isOpen_univ := fun _ _=>⟨1,zero_lt_one,fun _ _=>Set.mem_univ _⟩
  isOpen_inter := by
    intro U V u v F hF
    obtain ⟨r,rp,fr⟩ := u F hF.1
    obtain ⟨s,sp,fs⟩ := v F hF.2
    refine ⟨min r s,lt_min rp sp,?_⟩
    rintro G ⟨h,hh⟩
    exact ⟨fr G ⟨h,fun z hz=>(hh z hz).trans_le (min_le_left _ _)⟩,
      fs G ⟨h,fun z hz=>(hh z hz).trans_le (min_le_right _ _)⟩⟩
  isOpen_sUnion := by
    rintro Ss os F ⟨U,hu,h⟩
    obtain ⟨r,rp,fr⟩ := os U hu F h
    exact ⟨r,rp,fun G g=>⟨U,hu,fr G g⟩⟩

/-- Uniform-on-boundary closeness along a reparametrization implies the
upper Vietoris conditions for every preserved compact piece of boundary. -/
theorem open_range_subset {S : Set StdSquare} (cs:IsCompact S) (sf : S⊆frame)
    (inv : ∀ h:Admissible, h.homeo '' S=S) {U : Set X} (op:IsOpen U) :
    IsOpen {F : BoundaryTest X | F.raw.val '' S ⊆ U} := by
  intro F hF
  obtain ⟨r,rp,buf⟩ := (cs.image F.raw.val.continuous).exists_thickening_subset_open op hF
  refine ⟨r,rp,?_⟩
  rintro G ⟨h,hh⟩ _ ⟨z,hz,rfl⟩
  obtain ⟨w,sw,rfl⟩ := (inv h).symm ▸ hz
  exact buf (mem_thickening_iff.mpr ⟨F.raw.val w,mem_image_of_mem _ sw,by simpa only [dist_comm] using hh w (sf sw)⟩)

/-- The chart test map is continuous for the boundary distance even
without identifying different interior parametrizations. -/
def fromChart (q : Quad X) : BoundaryTest X := ⟨embeddedTest q⟩
theorem continuous_fromChart : Continuous (fromChart (X:=X)) := by
  apply continuous_def.mpr
  intro U op
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  obtain ⟨r,rp,cast⟩ := op (fromChart q) hq
  let V := {s : Quad X | ∀ t : StdSquare, dist ((embeddedTest q).val t) ((embeddedTest s).val t)<r}
  have ev : Continuous (fun z : Quad X × StdSquare => (embeddedTest z.1).val z.2) :=
    continuous_eval.comp (((continuous_subtype_val.comp continuous_embeddedTest).comp continuous_fst).prodMk continuous_snd)
  have cond : IsOpen {z : Quad X × StdSquare | dist ((embeddedTest q).val z.2) ((embeddedTest z.1).val z.2)<r} :=
    isOpen_lt (((embeddedTest q).val.continuous.comp continuous_snd).dist ev) continuous_const
  have H := open_all_moving (k:=fun _ : Quad X => (⊤ : Compacts StdSquare)) continuous_const cond
  have ov : IsOpen V := by
    convert H using 1
    ext x; exact ⟨fun h t _=>h t,fun h t=>h t (mem_univ t)⟩
  exact ⟨V,(fun s hs=>cast _ ⟨identityReparam,fun t _=>hs t⟩),ov,fun _=>by simpa only [dist_self] using rp⟩

def boundaryGuard (q : Quad X) : Set (BoundaryTest X) := {F |
  (F.raw.val '' markSide false ⊆ {x | (q.chart x).1 < q.left}) ∧
  (F.raw.val '' markSide true ⊆ {x | q.right < (q.chart x).1}) ∧
  (F.raw.val '' frame ⊆ {x | |(q.chart x).2| < q.halfWidth})}

theorem boundaryGuard_open (q : Quad X) : IsOpen (boundaryGuard q) :=
  (open_range_subset (side_compact _) (side_in_frame _) (fun h=>h.marked_onto false)
    (isOpen_lt q.chart.continuous.fst continuous_const)).inter
  ((open_range_subset (side_compact _) (side_in_frame _) (fun h=>h.marked_onto true)
    (isOpen_lt continuous_const q.chart.continuous.fst)).inter
   (open_range_subset frame_closed.isCompact (Subset.rfl) (fun h=>h.frame_onto)
    (isOpen_lt q.chart.continuous.snd.abs continuous_const)))

theorem boundaryGuard_iff (q : Quad X) (F : BoundaryTest X) :
    F∈boundaryGuard q ↔ hardGuard q F.raw := by
  constructor
  · rintro ⟨hl,hr,hf⟩
    exact ⟨fun t=>hl (mem_image_of_mem _ (mem_range_self t)),fun t=>hr (mem_image_of_mem _ (mem_range_self t)),
      slab_controlled_by_frame q F.raw (fun t mt=>hf (mem_image_of_mem _ mt))⟩
  · rintro ⟨hl,hr,hf⟩
    refine ⟨?_,?_,?_⟩
    · rintro x ⟨u,⟨z,zu⟩,ux⟩
      rw [←ux,←zu];exact hl z
    · rintro x ⟨u,⟨z,zu⟩,ux⟩
      rw [←ux,←zu];exact hr z
    · rintro x ⟨z,_,zx⟩
      rw [←zx];exact hf z

theorem boundary_record_read [LocallyCompactSpace X] {R : BoundaryTest X → BoundaryTest X → Prop}
    {z : State R × CanonicalState X} (matched : z ∈ closure (sideMatched R BoundaryTest.raw)) (q : Quad X) :
    q ∈ z.2.crossed ↔ fromChart q ∈ z.1.crossed := by
  apply closure_physical_reads fromChart continuous_fromChart (sideMatched R BoundaryTest.raw) _ _ matched q
  · rintro ⟨a,b⟩ ⟨V,full,native⟩ t ht
    exact (full _).mpr ((embeddedCrossed_chart V t).mpr ((native t).mp ht))
  · intro easy hard h
    refine ⟨boundaryGuard easy,boundaryGuard_open _,(boundaryGuard_iff _ _).mpr (hardGuard_chart h),?_⟩
    rintro ⟨a,b⟩ ⟨V,full,native⟩ ⟨F,near,c⟩
    exact (native _).mpr (hardGuard_pull ((boundaryGuard_iff _ _).mp near) ((full F).mp c))
#print axioms boundary_record_read
end KiwiLean.R404.GPSBoundary
