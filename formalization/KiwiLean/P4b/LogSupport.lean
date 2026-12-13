import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A supporting functional of the finite concave log probability.
Using the strict hypograph avoids any differentiability hypothesis. -/
namespace KiwiLean.P4b.Gauss
open Real Set
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem log_support {p : (ι → ℝ) → ℝ} (hp : ∀ x, 0 < p x) (hm : Monotone p)
    (hj : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u+v = 1 → ∀ x y,
      p x ^ u * p y ^ v ≤ p (u • x + v • y)) :
    ∃ ν : ι → ℝ, (∀ i, 0 ≤ ν i) ∧ ∀ x, p x ≤ p 0 * exp (∑ i, ν i * x i) := by
  classical
  let g := fun x ↦ log (p x)
  have hc : ConcaveOn ℝ univ g := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ u v hu hv hs
    have h := Real.log_le_log (mul_pos (rpow_pos_of_pos (hp x) u) (rpow_pos_of_pos (hp y) v))
      (hj hu hv hs x y)
    rw [Real.log_mul (rpow_pos_of_pos (hp x) _).ne' (rpow_pos_of_pos (hp y) _).ne',
      Real.log_rpow (hp x),Real.log_rpow (hp y)] at h
    exact h
  have hc' : Continuous g := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  have ho : IsOpen {z : (ι → ℝ) × ℝ | z.1 ∈ univ ∧ z.2 < g z.1} := by
    simp only [mem_univ,true_and]
    exact isOpen_lt continuous_snd (hc'.comp continuous_fst)
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point hc.convex_strict_hypograph ho
    (x := (0,g 0)) (by simp)
  let c := L (0,1)
  have hlin (x : ι → ℝ) (r : ℝ) : L (x,r) = L (x,0) + r*c := by
    calc
      _ = L ((x,0) + r • ((0,1) : (ι → ℝ) × ℝ)) := by simp
      _ = _ := by rw [map_add,map_smul,smul_eq_mul]
  have hc₀ : 0 < c := by
    have h := hL (0,g 0 - 1) ⟨mem_univ _,sub_lt_self _ zero_lt_one⟩
    rw [hlin,hlin 0 (g 0)] at h
    linarith
  let e : ι → ι → ℝ := fun i ↦ Pi.single i 1
  let ν := fun i ↦ -L (e i,0) / c
  have hsum (x : ι → ℝ) : (∑ i, ν i * x i) * c = -L (x,0) := by
    have he : (∑ i, x i • ((e i,0) : (ι → ℝ) × ℝ)) = (x,0) := by
      ext j
      · simp [e,Prod.fst_sum,Pi.single_apply,Finset.sum_apply]
      · simp [Prod.snd_sum]
    have h := congrArg L he
    rw [map_sum] at h
    simp only [map_smul,smul_eq_mul] at h
    rw [← h,Finset.sum_mul,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold ν
    field_simp
  have hub (x : ι → ℝ) : p x ≤ p 0 * exp (∑ i, ν i * x i) := by
    rw [← Real.exp_log (hp x),← Real.exp_log (hp 0),← exp_add,exp_le_exp]
    by_contra! h
    have hv := hL (x,g 0 + ∑ i, ν i * x i) ⟨mem_univ _,h⟩
    rw [hlin,hlin 0 (g 0),add_mul,hsum] at hv
    linarith only [hv,show L (0,0) = 0 from map_zero L]
  refine ⟨ν,?_,hub⟩
  intro i
  have h₀ : 0 ≤ e i := by
    intro j
    simp [e,Pi.single_apply]
    split <;> norm_num
  have h₁ := (hm h₀).trans (hub (e i))
  have h₂ : 1 ≤ exp (∑ j, ν j * e i j) :=
    (mul_le_mul_iff_right₀ (hp 0)).mp (by rwa [mul_one])
  simpa [e,Pi.single_apply] using Real.one_le_exp_iff.mp h₂

#print axioms log_support
end
end KiwiLean.P4b.Gauss
