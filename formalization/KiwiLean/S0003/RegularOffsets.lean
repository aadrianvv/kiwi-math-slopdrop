import KiwiLean.S0003.Hyperplanes
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Lebesgue-almost every vector of offsets gives a regular
arrangement for any fixed normal vectors, including repeated ones. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def attainable (F : α → V →L[ℝ] ℝ) (s : Finset α) : Submodule ℝ (α → ℝ) where
  carrier := {a | (level F a s).Nonempty}
  zero_mem' := ⟨0,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro a b ⟨x,p⟩ ⟨y,q⟩
    exact ⟨x+y,fun i h => by rw [map_add,p i h,q i h];rfl⟩
  smul_mem' := by
    rintro r a ⟨x,p⟩
    exact ⟨r • x,fun i h => by rw [map_smul,p i h];rfl⟩

theorem regular_ae [Fintype α] (F : α → V →L[ℝ] ℝ) :
    ∀ᵐ a ∂(volume : Measure (α → ℝ)), Regular F a := by
  apply ae_all_iff.mpr
  intro s
  by_cases h : attainable F s = ⊤
  · exact Eventually.of_forall fun _ _ b => show b ∈ attainable F s by rw [h];trivial
  have E : ∀ᵐ a ∂(volume : Measure (α → ℝ)), a ∉ attainable F s := by
    rw [ae_iff]
    simpa only [not_not] using! Measure.addHaar_submodule volume _ h
  filter_upwards [E] with a r
  exact fun q => (r q).elim

lemma section_rank [FiniteDimensional ℝ V] {F : α → V →L[ℝ] ℝ} {a : α → ℝ}
    (h : Regular F a) {s : Finset α} (g : (level F a s).Nonempty) :
    s.card ≤ Module.finrank ℝ V := by
  classical
  let L : V →ₗ[ℝ] (s → ℝ) := LinearMap.pi (fun i : s => (F i).toLinearMap)
  have E : Function.Surjective L := by
    intro b
    obtain ⟨x,q⟩ := h s g (fun i => if e : i ∈ s then b ⟨i,e⟩ else 0)
    refine ⟨x,?_⟩
    ext i
    simpa only [dite_true,i.property] using! q i i.property
  simpa only [Module.finrank_pi,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_surjective E

end Arrangement
end KiwiLean.S0003
