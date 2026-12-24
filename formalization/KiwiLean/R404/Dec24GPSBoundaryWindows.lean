import KiwiLean.R404.Dec24GPSLiteralBoundaryMetric
import KiwiLean.R404.Dec24OpenExhaustion
/-! Genuine bounded-window exhaustion on the original boundary-gauge
test space. For (9.7) it is enough to observe tests in growing coordinate
squares. The open sets are justified from the boundary extrema theorem,
not by assuming uniform convergence on the interiors of the quad maps. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open TopologicalSpace Set Topology GPSHereditary GPSQuad
variable {X:Type*} [MetricSpace X]
def box (χ:X≃ₜℝ×ℝ) (r:ℝ) : Set X := {x | |(χ x).1| < r ∧ |(χ x).2| < r}
def boxTests (χ:X≃ₜℝ×ℝ) (r:ℝ) : Set (BoundaryTest X) :=
  {F | range F.raw.val ⊆ box χ r}
theorem rectangle_iff_boundary (χ:X≃ₜℝ×ℝ) (r:ℝ) (F : BoundaryTest X) :
    range F.raw.val ⊆ box χ r ↔ F.raw.val '' frame ⊆ box χ r := by
  constructor
  · exact fun incl=> (image_subset_range _ _).trans incl
  · intro onFrame
    let read (sw:Bool) : C(StdSquare,ℂ) := ⟨fun z=>
       if sw then Complex.mk (χ (F.raw.val z)).2 (χ (F.raw.val z)).1
       else Complex.mk (χ (F.raw.val z)).1 (χ (F.raw.val z)).2,by
         cases sw
         · exact Complex.equivRealProdCLM.symm.continuous.comp (χ.continuous.comp F.raw.val.continuous)
         · exact Complex.equivRealProdCLM.symm.continuous.comp (((χ.continuous.comp F.raw.val.continuous).snd).prodMk (χ.continuous.comp F.raw.val.continuous).fst)⟩
    have inj (s : Bool) : Function.Injective (read s) := by
      intro a b eq
      apply F.raw.2
      apply χ.injective
      cases s
      · exact Prod.ext (congrArg Complex.re eq) (congrArg Complex.im eq)
      · exact Prod.ext (congrArg Complex.im eq) (congrArg Complex.re eq)
    rintro _ ⟨z,rfl⟩
    exact ⟨abs_re_controlled_by_frame (read false) (inj false) (fun u hu=>(onFrame (mem_image_of_mem _ hu)).1) z,
      abs_re_controlled_by_frame (read true) (inj true) (fun u hu=>(onFrame (mem_image_of_mem _ hu)).2) z⟩
theorem boxTests_open (χ:X≃ₜℝ×ℝ) (r:ℝ) : IsOpen (boxTests χ r) := by
  have E : boxTests χ r = {F:BoundaryTest X | F.raw.val '' frame ⊆ box χ r} := Set.ext (rectangle_iff_boundary χ r)
  rw [E]
  exact open_range_subset frame_closed.isCompact (Subset.rfl) (fun h=>h.frame_onto)
    ((isOpen_lt χ.continuous.fst.abs continuous_const).inter (isOpen_lt χ.continuous.snd.abs continuous_const))

theorem cover_boxTests (χ:X≃ₜℝ×ℝ) (F : BoundaryTest X) : ∃ n:ℕ,F∈boxTests χ (n:ℝ) := by
  let K := range (fun z=>χ (F.raw.val z))
  have ck : IsCompact K := isCompact_range (χ.continuous.comp F.raw.val.continuous)
  obtain ⟨A,bound⟩ := ck.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt A
  refine ⟨n,?_⟩
  rintro _ ⟨z,rfl⟩
  have h := (bound _ (mem_range_self (f:=fun a=>χ (F.raw.val a)) z)).trans_lt hn
  change max ‖(χ (F.raw.val z)).1‖ ‖(χ (F.raw.val z)).2‖ < (n:ℝ) at h
  change |(χ (F.raw.val z)).1| < (n:ℝ) ∧ |(χ (F.raw.val z)).2| < (n:ℝ)
  simpa only [Real.norm_eq_abs,max_lt_iff] using h

theorem full_boundary_metric_from_windows (χ:X≃ₜℝ×ℝ) (R:BoundaryTest X→BoundaryTest X→Prop)
    [∀ n:ℕ,MetrizableSpace (GPSHereditary.State (windowRelation R (boxTests χ (n:ℝ))))] :
    MetrizableSpace (GPSHereditary.State R) :=
  metrizable_from_countably_many_windows (fun n=>boxTests_open χ (n:ℝ)) (cover_boxTests χ)
#print axioms full_boundary_metric_from_windows
end KiwiLean.R404.GPSBoundary
