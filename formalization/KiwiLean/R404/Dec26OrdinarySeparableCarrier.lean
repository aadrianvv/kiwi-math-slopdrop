import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Compactness.Compact

/-! Any countable microscopic catalogue and its reversed pictures generate
a closed, complete, separable state space, even if the surrounding complete
metric space of unbounded families is nonseparable. No loss on admissible
curves or limits. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryCarrier
open Set Topology TopologicalSpace
open scoped Classical
variable {Z ι : Type*} [MetricSpace Z] (j : Z ≃ᵢ Z) (b : Z) (a : ι→Z)

def seed : Set Z := insert b (range a ∪ j '' (range a))
def carrier : Set Z := closure (seed j b a)

theorem base_mem : b ∈ carrier j b a := subset_closure (mem_insert _ _)
theorem item_mem (i : ι) : a i ∈ carrier j b a := subset_closure (mem_insert_of_mem _ (Or.inl (mem_range_self i)))

theorem separable [Countable ι] : SeparableSpace (carrier j b a) := by
  have hc : (seed j b a).Countable := ((countable_range a).union ((countable_range a).image j)).insert b
  exact hc.isSeparable.closure.separableSpace

theorem complete [CompleteSpace Z] : CompleteSpace (carrier j b a) := isClosed_closure.isComplete.completeSpace_coe

theorem stable (jj : ∀z,j (j z)=z) (jb : j b=b) {z : Z} (hz : z∈carrier j b a) :
    j z∈carrier j b a := by
  have seed_maps : MapsTo j (seed j b a) (seed j b a) := by
    rintro u (hu | (hu | ⟨v,hv,rfl⟩))
    · rw [hu,jb]; exact mem_insert _ _
    · exact mem_insert_of_mem _ (Or.inr ⟨_,hu,rfl⟩)
    · rw [jj]; exact mem_insert_of_mem _ (Or.inl hv)
  exact seed_maps.closure j.continuous hz

def symm (jj : ∀z,j (j z)=z) (jb : j b=b) : carrier j b a ≃ᵢ carrier j b a where
  toFun := fun x => ⟨j x.1,stable j b a jj jb x.2⟩
  invFun := fun x => ⟨j x.1,stable j b a jj jb x.2⟩
  left_inv := fun x => Subtype.ext (jj x.1)
  right_inv := fun x => Subtype.ext (jj x.1)
  isometry_toFun := fun x y => j.isometry x.1 y.1

def pin (z : Z) : carrier j b a := if hz : z ∈ carrier j b a then ⟨z,hz⟩ else ⟨b,base_mem j b a⟩

theorem pin_of_mem {z : Z} (mem : z ∈ carrier j b a) : (pin j b a z).val = z := by
  simp only [pin,dite_eq_left mem]

theorem pin_natural (jj : ∀z,j (j z)=z) (jb : j b=b) (z : Z) :
    pin j b a (j z) = symm j b a jj jb (pin j b a z) := by
  apply Subtype.ext
  by_cases ok : z∈carrier j b a
  · rw [pin_of_mem j b a (stable j b a jj jb ok)]
    change j z = j ((pin j b a z).val)
    rw [pin_of_mem j b a ok]
  · have no : j z∉carrier j b a := fun h => ok ((jj z) ▸ stable j b a jj jb h)
    change (pin j b a (j z)).val = j ((pin j b a z).val)
    simp only [pin,dite_eq_right no,dite_eq_right ok,jb]

theorem compact_pinned {Y : Type*} (q : Y→Z) (B : Set Y)
    (ok : ∀x∈B,q x∈carrier j b a) (cp : IsCompact (closure (q '' B))) :
    IsCompact (closure ((fun x => pin j b a (q x)) '' B)) := by
  have eq : Subtype.val '' ((fun x => pin j b a (q x)) '' B) = q '' B := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,(pin_of_mem j b a (ok x hx)).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,pin_of_mem j b a (ok x hx)⟩
  apply Subtype.isCompact_iff.mpr
  have H := (isClosed_closure : IsClosed (carrier j b a)).isClosedEmbedding_subtypeVal.isClosedMap.closure_image_eq_of_continuous continuous_subtype_val ((fun x => pin j b a (q x)) '' B)
  exact (H ▸ (eq ▸ cp))

#print axioms separable
#print axioms pin_natural
#print axioms compact_pinned
end KiwiLean.R404.OrdinaryCarrier
end

