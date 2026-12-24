import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Data.Set.Finite.Lemmas

/-! A finite relabelling is not an extra decoration of the raw cluster law.
A Borel, relabelling-invariant event on a fixed cardinality stratum has a
genuine Borel read on the raw record. We use a Borel fundamental domain;
no continuity or prior measurability for arbitrary sorted labels is used. -/
noncomputable section
open Real Set Function MeasureTheory
open scoped Classical
namespace KiwiLean.R404.GPSLabels

theorem raw_measurable_event {X Y G:Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] [Finite G]
    (q:X→Y) (mq:Measurable q) (move:G→X→X) (mm:∀g,Measurable (move g))
    (fiber:∀x y,q y=q x ↔ ∃g,move g x=y) (E:Set X) (me:MeasurableSet E)
    (inv:∀x y,q x=q y→(x∈E ↔ y∈E)):
    MeasurableSet (q '' E) ∧ (q ⁻¹' (q '' E))=E:=by
  let code:=embeddingReal X
  have B:=measurableEmbedding_embeddingReal X
  have M:Measurable code:=B.measurable
  let F:Set X:={x|∀g,code x≤code (move g x)}
  have mf:MeasurableSet F:=by
    have eq:F=⋂g,{x|code x≤code (move g x)}:=Set.ext (fun _=>Set.mem_iInter.symm)
    rw [eq];exact MeasurableSet.iInter (fun g=>measurableSet_le M (M.comp (mm g)))
  have unique:Set.InjOn q F:=by
    intro x hx y hy eq
    obtain ⟨g,eg⟩:=(fiber x y).mp eq.symm
    obtain ⟨h,eh⟩:=(fiber y x).mp eq
    exact B.injective (le_antisymm (eg ▸ hx g) (eh ▸ hy h))
  have lift(x:X):∃y∈F,q y=q x:=by
    let S:Set X:=Set.range (fun g=>move g x)
    have base:x∈S:=(fiber x x).mp rfl
    obtain ⟨y,mem,minimal⟩:=Set.exists_min_image S code (Set.finite_range _) ⟨x,base⟩
    have eq:q y=q x:=(fiber x y).mpr mem
    refine ⟨y,fun g=>minimal _ ((fiber x _).mp (((fiber y _).mpr ⟨g,rfl⟩).trans eq)),eq⟩
  have eq:q '' E=q '' (E∩F):=by
    apply Subset.antisymm _ (image_mono inter_subset_left)
    rintro z ⟨x,hx,rfl⟩;obtain ⟨y,hy,e⟩:=lift x
    exact ⟨y,⟨(inv y x e).mpr hx,hy⟩,e⟩
  refine ⟨by rw [eq];exact (me.inter mf).image_of_measurable_injOn mq (unique.mono inter_subset_right),?_⟩
  apply Subset.antisymm _ (subset_preimage_image q E)
  rintro x ⟨y,hy,eq⟩;exact (inv y x eq).mp hy

#print axioms raw_measurable_event
end KiwiLean.R404.GPSLabels
