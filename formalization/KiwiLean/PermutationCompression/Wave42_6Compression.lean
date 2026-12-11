import KiwiLean.PermutationCompression.Wave42_6SparseProbability
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace KiwiLean.Wave42_6
open scoped BigOperators RealInnerProductSpace
variable {α : Type*} [Fintype α]

local notation "E" => EuclideanSpace ℝ α

noncomputable def permCoord (p : Equiv.Perm α) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p

theorem permCoord_apply (p : Equiv.Perm α) (v : E) (i : α) :
    (permCoord p v) i = v (p.symm i) := rfl

noncomputable def compressionValues (V : Submodule ℝ E) (p : Equiv.Perm α) : Set ℝ :=
  {z | ∃ x ∈ V, ∃ y ∈ V, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ z = |⟪x, permCoord p y⟫|}

noncomputable def compressionSize (V : Submodule ℝ E) (p : Equiv.Perm α) : ℝ :=
  sSup (compressionValues V p)

theorem compressionValues_le_one (V : Submodule ℝ E) (p : Equiv.Perm α) :
    ∀ z ∈ compressionValues V p, z ≤ 1 := by
  rintro z ⟨x,_,y,_,hx,hy,rfl⟩
  have H := abs_real_inner_le_norm x (permCoord p y)
  simpa [hx,hy] using H

theorem compressionSize_le_one (V : Submodule ℝ E) (p : Equiv.Perm α) :
    compressionSize V p≤1 := by
  apply Real.sSup_le
  · intro z hz
    exact compressionValues_le_one V p z hz
  · norm_num

theorem inner_le_compressionSize {V : Submodule ℝ E} (p : Equiv.Perm α)
    {x y : E} (hx : x∈V) (hy : y∈V) (hxn : ‖x‖=1) (hyn : ‖y‖=1) :
    |⟪x, permCoord p y⟫| ≤ compressionSize V p :=
  le_csSup ⟨1,compressionValues_le_one V p⟩ ⟨x,hx,y,hy,hxn,hyn,rfl⟩

theorem permCoord_inner_sum (p : Equiv.Perm α) (x y : E) :
    ⟪x, permCoord p y⟫ = ∑ i : α, x (p i)*y i := by
  rw [PiLp.inner_apply]
  have H := Equiv.sum_comp p (fun i : α => x i * y (p.symm i))
  simpa [permCoord_apply,Real.inner_apply,mul_comm] using H.symm

theorem sparse_compression_one_overlap [DecidableEq α]
    {V : Submodule ℝ E} {s : Finset α} {p : Equiv.Perm α} {a : α} {m : ℝ}
    (ha : overlap s p = {a}) (hm : 0 < m)
    (hW : ∀ i∈s, ∃ w ∈ V, ‖w‖=1 ∧ |w i|=1/Real.sqrt m ∧ ∀ j∉s, w j=0) :
    1/m ≤ compressionSize V p := by
  have hM : a ∈ overlap s p := by simp [ha]
  have hXY : a∈s ∧ p a∈s := Finset.mem_filter.mp hM
  obtain ⟨y,hy,hyn,hya,hyS⟩ := hW a hXY.1
  obtain ⟨x,hx,hxn,hxa,hxS⟩ := hW (p a) hXY.2
  have H := inner_le_compressionSize p hx hy hxn hyn
  rw [permCoord_inner_sum,Finset.sum_eq_single a] at H
  · rw [abs_mul,hxa,hya,← mul_div_mul_comm,one_mul,Real.mul_self_sqrt hm.le] at H
    exact H
  · intro i _ hi
    by_cases hI : i∈s
    · have hJ : p i∉s := by
        intro hJ
        have hK : i∈overlap s p := Finset.mem_filter.mpr ⟨hI,hJ⟩
        rw [ha,Finset.mem_singleton] at hK
        exact hi hK
      rw [hxS _ hJ,zero_mul]
    · rw [hyS _ hI,mul_zero]
  · simp

#print axioms sparse_compression_one_overlap

end KiwiLean.Wave42_6
