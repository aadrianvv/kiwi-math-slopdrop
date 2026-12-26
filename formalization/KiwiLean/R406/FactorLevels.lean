import KiwiLean.R406.Phase
import KiwiLean.R406.FactorProduct

/-! Integer levels of a continuous increasing argument enumerate the zeros in order. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open Real

theorem odd_pi_iff {t : ℝ} (ht : 0 ≤ t) :
    Complex.exp ((t:ℂ)*I) = -1 ↔ ∃ k : ℕ, t = (2 * (k:ℝ) + 1) * π := by
  rw [← Complex.exp_pi_mul_I,Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k,hk⟩
    have e : t = (2 * (k:ℝ) + 1) * π := by
      apply_fun Complex.im at hk
      simp at hk
      linarith
    have p : 0 ≤ k := by
      by_contra! h
      have l : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [Real.pi_pos]
    exact ⟨k.toNat,by rw [←Int.cast_natCast,Int.toNat_of_nonneg p]; exact e⟩
  · rintro ⟨k,rfl⟩
    refine ⟨k,?_⟩
    push_cast
    ring

private theorem enumerate_le {u v : ℕ → ℝ} (hu : StrictMono u) (hv : StrictMono v)
    (sub : ∀ i, ∃ j, u i = v j) (n : ℕ) : v n ≤ u n := by
  choose b hb using sub
  have sm : StrictMono b := fun i j h => hv.lt_iff_lt.mp (by rw [←hb,←hb];exact hu h)
  rw [hb]
  exact hv.monotone (sm.id_le n)

theorem enumerate_odd_pi {E : ℕ → ℝ} {F : ℝ → ℝ} (pos : ∀ i, 0 < E i)
    (mono : StrictMono E) (fc : Continuous F) (fz : F 0 = 0) (sm : StrictMono F)
    (e : ∀ t : ℝ, 0 ≤ t → ((∃ i, t = E i) ↔ ∃ k : ℕ, F t = (2 * (k:ℝ) + 1) * π))
    (n : ℕ) : F (E n) = (2 * (n:ℝ) + 1) * π := by
  let v := fun k : ℕ => (2 * (k:ℝ) + 1) * π
  have st : StrictMono v := by
    intro i j h
    exact mul_lt_mul_of_pos_right (by gcongr) Real.pi_pos
  have first := enumerate_le (sm.comp mono) st (fun i => (e _ (pos i).le).mp ⟨i,rfl⟩)
  refine le_antisymm (enumerate_le st (sm.comp mono) ?_ n) (first n)
  intro k
  have p : F 0 ≤ v k := by rw [fz]; unfold v; positivity
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc (pos k).le fc.continuousOn ⟨p,first k⟩
  obtain ⟨i,rfl⟩ := (e x hx.1).mpr ⟨k,eq⟩
  exact ⟨i,eq.symm⟩

end KiwiLean.R406
