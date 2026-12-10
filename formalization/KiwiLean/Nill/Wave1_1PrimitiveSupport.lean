import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

namespace KiwiLean.Wave1_1

/-- Dividing an integer-valued functional by the positive generator of its
image preserves its orientation and produces a primitive lattice height. -/
theorem primitive_support_normal
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : AddSubgroup E) (u : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ L, ∃ n : ℤ, u x = n)
    (hproper : ∃ x ∈ L, u x ≠ 0) :
    ∃ (v : E →ₗ[ℝ] ℝ) (d : ℝ), 0 < d ∧ v = d • u ∧
      (∀ x ∈ L, ∃ n : ℤ, v x = n) ∧
      (∀ n : ℤ, ∃ x ∈ L, v x = n) := by
  let A : AddSubgroup ℤ :=
    { carrier := {n | ∃ x ∈ L, u x = n}
      zero_mem' := ⟨0, L.zero_mem, by simp⟩
      add_mem' := by
        rintro m n ⟨x,hx,hxr⟩ ⟨y,hy,hyr⟩
        exact ⟨x+y,L.add_mem hx hy,by rw [map_add,hxr,hyr,Int.cast_add]⟩
      neg_mem' := by
        rintro m ⟨x,hx,hxr⟩
        exact ⟨-x,L.neg_mem hx,by rw [map_neg,hxr,Int.cast_neg]⟩ }
  obtain ⟨g,hg⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp A.isAddCyclic
  have hdiv (m : ℤ) (hm : m ∈ A) : (g : ℤ) ∣ m := by
    have h : (⟨m,hm⟩ : A) ∈ AddSubgroup.zmultiples g := by rw [hg]; trivial
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    exact ⟨k, by simpa [zsmul_eq_mul, mul_comm] using congrArg Subtype.val hk.symm⟩
  have hg0 : (g : ℤ) ≠ 0 := by
    intro h
    obtain ⟨x,hx,hn⟩ := hproper
    obtain ⟨k,hk⟩ := hint x hx
    have hd := hdiv k ⟨x,hx,hk⟩
    rw [h, zero_dvd_iff] at hd
    exact hn (by simp [hk,hd])
  obtain ⟨a,ha,hh⟩ := g.property
  rcases lt_or_gt_of_ne hg0 with hneg | hpos
  · let G : ℝ := (g : ℤ)
    have hG : G < 0 := by dsimp [G]; exact_mod_cast hneg
    let d : ℝ := (-G)⁻¹
    have hd : 0 < d := inv_pos.mpr (neg_pos.mpr hG)
    refine ⟨d • u, d, hd, rfl, ?_, ?_⟩
    · intro x hx
      obtain ⟨m,hm⟩ := hint x hx
      obtain ⟨k,hk⟩ := hdiv m ⟨x,hx,hm⟩
      refine ⟨-k, ?_⟩
      change d * u x = _
      rw [hm,hk,Int.cast_mul,Int.cast_neg]
      change (-G)⁻¹ * (G * (k : ℝ)) = -(k : ℝ)
      field_simp [show G ≠ 0 by linarith]
    · intro n
      refine ⟨n • (-a), L.zsmul_mem (L.neg_mem ha) n, ?_⟩
      change d * u (n • (-a)) = _
      rw [map_zsmul, map_neg, hh, zsmul_eq_mul]
      change (-G)⁻¹ * ((n : ℝ) * -G) = _
      field_simp [show G ≠ 0 by linarith]
  · let G : ℝ := (g : ℤ)
    have hG : 0 < G := by dsimp [G]; exact_mod_cast hpos
    let d : ℝ := G⁻¹
    have hd : 0 < d := inv_pos.mpr hG
    refine ⟨d • u, d, hd, rfl, ?_, ?_⟩
    · intro x hx
      obtain ⟨m,hm⟩ := hint x hx
      obtain ⟨k,hk⟩ := hdiv m ⟨x,hx,hm⟩
      refine ⟨k, ?_⟩
      change d * u x = _
      rw [hm,hk,Int.cast_mul]
      change G⁻¹ * (G * (k : ℝ)) = _
      field_simp [show G ≠ 0 by linarith]
    · intro n
      refine ⟨n • a, L.zsmul_mem ha n, ?_⟩
      change d * u (n • a) = _
      rw [map_zsmul, hh, zsmul_eq_mul]
      change G⁻¹ * ((n : ℝ) * G) = _
      field_simp [show G ≠ 0 by linarith]

#print axioms primitive_support_normal
end KiwiLean.Wave1_1

