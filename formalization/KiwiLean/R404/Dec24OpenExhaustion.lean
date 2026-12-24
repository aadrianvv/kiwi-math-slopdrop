import KiwiLean.R404.Dec24HereditaryRestriction
import Mathlib.Topology.MetricSpace.PiNat
/-! Full-plane Schramm--Smirnov hit/miss topology equals observation in
an exhausting family of open bounded windows (cf. GPS (9.7)). This
topological statement needs no a priori whole-plane metrizability or
well-separated boundaries and no convergence of individual quad bits. -/
noncomputable section
namespace KiwiLean.R404.GPSHereditary
open Set TopologicalSpace Topology
variable {X J : Type*} [TopologicalSpace X] {r : X → X → Prop}

abbrev windowRelation (r : X → X → Prop) (A : Set X) (x y : A) := r x.val y.val
def windowState (A : Set X) (s : State r) : State (windowRelation r A) :=
  restrictAlong Subtype.val continuous_subtype_val (fun h => h) s

theorem continuous_windowState {A : Set X} (o : IsOpen A) : Continuous (windowState (r:=r) A) := by
  apply continuous_generateFrom_iff.mpr
  rintro U (⟨q,rfl⟩|⟨S,os,rfl⟩)
  · exact isOpen_miss (r:=r) q.val
  · have eq : windowState (r:=r) A ⁻¹' hit S = hit (r:=r) (Subtype.val '' S) := by
      ext k
      exact ⟨fun ⟨x,hx,c⟩=>⟨x.val,mem_image_of_mem _ hx,c⟩,
        fun ⟨_,⟨x,hx,rfl⟩,c⟩=>⟨x,hx,c⟩⟩
    rw [eq]
    exact isOpen_hit (o.isOpenMap_subtype_val S os)

/-- This is an embedding already for arbitrary covers by open subspaces,
even with no separation assumptions about the full or the window states. -/
theorem embedding_all_windows (A : J → Set X) (op : ∀ i, IsOpen (A i)) (covers : ∀ x, ∃ i, x ∈ A i) :
    IsEmbedding (fun (s : State r) i => windowState (A i) s) := by
  let f := fun (s : State r) i => windowState (A i) s
  have cf : Continuous f := continuous_pi fun i => continuous_windowState (op i)
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp cf) ?_⟩,?_⟩
  · apply le_generateFrom
    rintro U (⟨q,rfl⟩|⟨S,os,rfl⟩)
    · obtain ⟨i,hi⟩ := covers q
      exact isOpen_induced_iff.mpr ⟨(fun v : ∀ j, State (windowRelation r (A j)) => v i) ⁻¹'
        (miss (⟨q,hi⟩:A i)),(isOpen_miss _).preimage (continuous_apply i),rfl⟩
    · let Z := ⋃ i, (fun v : ∀ j, State (windowRelation r (A j)) => v i) ⁻¹'
            (hit (r:=windowRelation r (A i)) (Subtype.val ⁻¹' S))
      have oz : IsOpen Z := isOpen_iUnion fun i => (isOpen_hit (os.preimage continuous_subtype_val)).preimage (continuous_apply i)
      refine isOpen_induced_iff.mpr ⟨Z,oz,?_⟩
      ext s
      constructor
      · intro w
        obtain ⟨i,x,hs,hc⟩ := mem_iUnion.mp w
        exact ⟨x.val,hs,hc⟩
      · rintro ⟨x,hx,hc⟩
        obtain ⟨i,hi⟩ := covers x
        exact mem_iUnion.mpr ⟨i,(⟨x,hi⟩:A i),hx,hc⟩
  · intro s t same
    apply State.ext_crossed
    ext x
    obtain ⟨i,hi⟩ := covers x
    have eq := congrArg State.crossed (congrFun same i)
    exact Set.ext_iff.mp eq (⟨x,hi⟩:A i)

theorem metrizable_from_countably_many_windows {A : ℕ → Set X} (op : ∀ i, IsOpen (A i))
    (covers : ∀ x, ∃ i, x ∈ A i) [∀ i, MetrizableSpace (State (windowRelation r (A i)))] :
    MetrizableSpace (State r) := by
  letI : ∀ i:ℕ, MetricSpace (State (windowRelation r (A i))) := fun i=>metrizableSpaceMetric _
  letI : MetricSpace (∀ i:ℕ,State (windowRelation r (A i))) := PiCountable.metricSpace
  exact (embedding_all_windows A op covers).metrizableSpace
#print axioms embedding_all_windows
#print axioms metrizable_from_countably_many_windows
end KiwiLean.R404.GPSHereditary
