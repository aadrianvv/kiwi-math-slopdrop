import KiwiLean.S0003.JointError
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! A summable majorant on offsets suffices for uniform truncation.
Only the omitted neighbors of a single center need distinct offsets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Mesh
open Set Filter MeasureTheory

variable {α Ω ι β : Type*} [LinearOrder α] [MeasurableSpace Ω]
  {P : Measure Ω} {G : Mesh α}

lemma omitted_sum {A : α → Set Ω} {T : α → Finset α} {s : Finset α}
    {b ε : ℝ} (hb : 0 < b) (i : α)
    {w : β → ℝ} {S : Finset β} (tail : ∀ t, Disjoint t S → ‖∑ j ∈ t, w j‖ < ε)
    (u : α → β) (inj : InjOn u (↑(G.earlier i \ T i) : Set α))
    (miss : ∀ j ∈ G.earlier i \ T i, u j ∉ S)
    (bound : ∀ j ∈ G.earlier i \ T i, P.real (joint A (insert j s)) ≤ b * w (u j)) :
    (∑ j ∈ G.earlier i \ T i, P.real (joint A (insert j s))) ≤ b * ε := by
  classical
  have B := tail ((G.earlier i \ T i).image u) (by
    apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact miss j hj)
  rw [Finset.sum_image inj, Real.norm_eq_abs] at B
  apply (Finset.sum_le_sum bound).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans B.le) hb.le

end KiwiLean.S0003.Mesh
