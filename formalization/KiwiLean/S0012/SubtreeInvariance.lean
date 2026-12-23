import KiwiLean.S0012.ExtendedSchedule
import KiwiLean.S0012.RouteInvariant
import KiwiLean.S0012.BoundarySegments

/-! Equivariance of the true probability measure, not just of the local
numeric split. Isomorphism conditions are imposed only on legal vertices,
so no dependence on missing vertices or on a presentation is introduced. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def subtreeReindex (φ : Reindex) (v : Address) : Reindex:=fun z=>φ (v++z)

theorem rename_append (φ : Reindex) (v z : Address) :
    rename φ (v++z)=rename φ v++rename (subtreeReindex φ v) z := by
  induction v generalizing φ with
  | nil=>rfl
  | cons i v ih=>simp only [List.cons_append,rename,ih];rfl

theorem subtreeReindex_iso {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) {v : Address} (hl : Legal T v) :
    PresentsIso (subtreeReindex φ v) (below T v) (below U (rename φ v)) := by
  intro z hz
  simpa only [rename_append,below,subtreeReindex] using h (v++z) ((legal_append T v z).mpr ⟨hl,hz⟩)

def renameRay (φ : Reindex) (x : BoundaryRay) : BoundaryRay := ⟨fun i=>φ (rayPrefix x.seq i) (x.seq i)⟩

theorem renameRay_prefix (φ : Reindex) (x : BoundaryRay) (n : ℕ) :
    rayPrefix (renameRay φ x).seq n=rename φ (rayPrefix x.seq n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [prefix_succ,prefix_succ,ih,rename_append];simp [renameRay,rename,subtreeReindex]

theorem measurable_renameRay (φ : Reindex) : Measurable (renameRay φ) := by
  apply continuous_boundary_mk.measurable.comp
  apply measurable_pi_iff.mpr;intro i
  exact (measurable_of_countable (fun p : Address×ℕ=>φ p.1 p.2)).comp ((measurable_boundary_prefix i).prodMk (measurable_ray_coord i))

theorem renameRay_preimage_cone (φ : Reindex) (v : Address) :
    renameRay φ ⁻¹' addressCone (rename φ v)=addressCone v := by
  ext x
  change rayPrefix (renameRay φ x).seq (rename φ v).length=rename φ v ↔ rayPrefix x.seq v.length=v
  rw [length_rename,renameRay_prefix];exact (rename_injective φ).eq_iff

theorem liveChildren_map {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) :
    (liveChildren T).map (φ []).toEmbedding=liveChildren U := by
  ext j;obtain ⟨i,rfl⟩:=(φ []).surjective j
  simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply,liveChildren_mem]
  have he:=(h [] trivial).2 i
  constructor
  · rintro ⟨hl,hi⟩;exact ⟨he.mp hl,(infinite_iso (shiftReindex_iso h i hl)).mp hi⟩
  · rintro ⟨hl,hi⟩;exact ⟨he.mpr hl,(infinite_iso (shiftReindex_iso h i (he.mpr hl))).mpr hi⟩

namespace Schedule
variable (s : Schedule)

theorem extendedLaw_iso {φ : Reindex} {T U : Tree} (hi : PresentsIso φ T U) (hT : InfiniteTree T) (i : ℕ) :
    s.extendedLaw U (φ [] i)=s.extendedLaw T i := by
  have hU:=(infinite_iso hi).mp hT
  by_cases h : Leafless T
  · have h' := (leafless_iso hi).mp h
    have h1:=h [] trivial;have h2:=h' [] trivial
    simp only [extendedLaw,h,h',if_true,s.childLaw_apply T h1,s.childLaw_apply U h2,s.transition_iso hi i]
  · have h' : ¬Leafless U:=fun hu=>h ((leafless_iso hi).mpr hu)
    simp only [extendedLaw,h,h',if_false,uniformChildLaw,liveChildren_nonempty hT,liveChildren_nonempty hU,dite_eq_left,PMF.ofFinset_apply]
    rw [←liveChildren_map hi];simp [unifSplit]

theorem extendedFlow_iso_cone {φ : Reindex} {T U : Tree} (hi : PresentsIso φ T U) (hT : InfiniteTree T) (v : Address) :
    s.extendedFlow T (addressCone v)=s.extendedFlow U (addressCone (rename φ v)) := by
  induction v using List.reverseRecOn with
  | nil=>exact (choiceFlow_cone_nil _).trans (choiceFlow_cone_nil _).symm
  | append_singleton v i ih=>
    rw [rename_append]
    change s.extendedFlow T (addressCone (v++[i]))=s.extendedFlow U (addressCone (rename φ v++[φ v i]))
    rw [s.extendedFlow_append,s.extendedFlow_append,←ih]
    by_cases h0:s.extendedFlow T (addressCone v)=0
    · simp [h0]
    · obtain ⟨hl,hI⟩:=s.extendedFlow_live_prefix hT v h0
      congr 1;exact (s.extendedLaw_iso (subtreeReindex_iso hi hl) hI i).symm

theorem extendedFlow_iso {φ : Reindex} {T U : Tree} (hi : PresentsIso φ T U) (hT : InfiniteTree T) :
    (s.extendedFlow T).map (renameRay φ)=s.extendedFlow U := by
  letI : IsProbabilityMeasure ((s.extendedFlow T).map (renameRay φ)):=
    Measure.isProbabilityMeasure_map (measurable_renameRay φ).aemeasurable
  apply measure_ext_cones;intro w
  obtain ⟨v,rfl⟩:=rename_surjective φ w
  rw [Measure.map_apply (measurable_renameRay φ) (measurable_addressCone _),renameRay_preimage_cone]
  exact s.extendedFlow_iso_cone hi hT v

theorem measurable_extendedFlow_cone (v : Address) : Measurable (fun T=>s.extendedFlow T (addressCone v)) := by
  induction v using List.reverseRecOn with
  | nil=>simpa only [extendedFlow,choiceFlow_cone_nil] using (measurable_const (a:=(1:ℝ≥0∞)) : Measurable (fun _ : Tree=>1))
  | append_singleton v i ih=>simp only [s.extendedFlow_append];exact ih.mul ((s.measurable_extendedLaw i).comp (measurable_below v))

theorem measurable_extendedFlow {B : Set BoundaryRay} (hB : MeasurableSet B) : Measurable (fun T=>s.extendedFlow T B) :=
  measurable_flow_of_cones s.extendedFlow s.measurable_extendedFlow_cone hB

#print axioms extendedFlow_iso
#print axioms measurable_extendedFlow
end Schedule
end
end KiwiLean.S0012
