import KiwiLean.S0001.CutStationary

/-! Green kernel constructed from reversible hitting-time Dirichlet solutions:
no assumption of its existence or diagonal identification is required.
The analytic spectral/dissipation use of this kernel belongs to a separate
part of the argument. -/
open scoped BigOperators
open Finset
noncomputable section
namespace KiwiLean.S0001.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

def greenKernel (w : V → ℝ) (h : V → V → ℝ) (x y : V) : ℝ :=
  (∑ z, w z * h y z) - h y x

omit [DecidableEq V] in
lemma green_has_zero_mean (w : V → ℝ) (h : V → V → ℝ) (y : V)
    (hsum : ∑ x, w x = 1) :
    ∑ x, w x * greenKernel w h x y = 0 := by
  unfold greenKernel
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, sub_self]

omit [DecidableEq V] in
lemma green_diag_bound (w : V → ℝ) (h : V → V → ℝ) (y : V) (H : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (h0 : ∀ x, 0 ≤ h y x) (hH : ∀ x, h y x ≤ H)
    (hy : h y y = 0) : 0 ≤ greenKernel w h y y ∧ greenKernel w h y y ≤ H := by
  unfold greenKernel
  rw [hy, sub_zero]
  refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw x) (h0 x), ?_⟩
  calc
    _ ≤ ∑ x, w x * H := Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hH x) (hw x)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

lemma fullL_sum_zero (a : V → V → ℝ) (hb : balanced a) (f : V → ℝ) :
    ∑ x, fullL a f x = 0 := by
  have he := weighted_flux_identity a f univ hb
  simpa [fullL] using he

lemma green_poisson (a : V → V → ℝ) (w : V → ℝ) (h : V → V → ℝ)
    (hb : balanced a) (hsum : ∑ x, w x = 1)
    (hd : ∀ y, dirichlet a w (h y) y) (x y : V) :
    fullL a (fun x ↦ greenKernel w h x y) x = cutDelta y x - w x := by
  have hL : fullL a (fun x ↦ greenKernel w h x y) x = - fullL a (h y) x := by
    unfold fullL greenKernel
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hL]
  by_cases hx : x = y
  · subst x
    have he := fullL_sum_zero a hb (h y)
    rw [← Finset.sum_erase_add univ _ (mem_univ y)] at he
    have he1 : (∑ z ∈ univ.erase y, fullL a (h y) z) = ∑ z ∈ univ.erase y, w z := by
      exact Finset.sum_congr rfl fun z hz ↦ (hd y).2 z (Finset.ne_of_mem_erase hz)
    rw [he1] at he
    rw [← Finset.sum_erase_add univ _ (mem_univ y)] at hsum
    simp [cutDelta]
    linarith
  · have hh := (hd y).2 x hx
    simp [fullL, cutDelta, hx, hh]

omit [DecidableEq V] in
lemma sum_green_trace_bound (w : V → ℝ) (h : V → V → ℝ) (H : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (h0 : ∀ y x, 0 ≤ h y x) (hH : ∀ y x, h y x ≤ H)
    (hd : ∀ y, h y y = 0) :
    (∑ y, w y * greenKernel w h y y) ≤ H := by
  calc
    _ ≤ ∑ y, w y * H := Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left (green_diag_bound w h y H hw hsum (h0 y) (hH y) (hd y)).2 (hw y)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

omit [DecidableEq V] in
lemma fullL_symm_pair (a : V → V → ℝ) (hs : ∀ x z, a x z = a z x)
    (f g : V → ℝ) :
    (∑ x, f x * fullL a g x) = ∑ x, g x * fullL a f x := by
  unfold fullL
  simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  have hD : (∑ x, ∑ z, f x * (a x z * g x)) =
      ∑ x, ∑ z, g x * (a x z * f x) := by
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hD]
  have hF : (∑ x, ∑ z, f x * (a x z * g z)) =
      ∑ x, ∑ z, g x * (a x z * f z) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by rw [hs z x]; ring
  rw [hF]

lemma green_symmetric (a : V → V → ℝ) (w : V → ℝ) (h : V → V → ℝ)
    (hs : ∀ x z, a x z = a z x) (hsum : ∑ x, w x = 1)
    (hd : ∀ y, dirichlet a w (h y) y) :
    ∀ x y, greenKernel w h x y = greenKernel w h y x := by
  intro x y
  have hb : balanced a := fun x ↦ Finset.sum_congr rfl fun z _ ↦ hs x z
  have he := fullL_symm_pair a hs (fun z ↦ greenKernel w h z x) (fun z ↦ greenKernel w h z y)
  simp_rw [green_poisson a w h hb hsum hd, mul_sub, Finset.sum_sub_distrib] at he
  have hm (u : V) : (∑ z, greenKernel w h z u * w z) = 0 := by
    simp_rw [mul_comm (greenKernel w h _ u)]
    exact green_has_zero_mean w h u hsum
  rw [hm x, hm y] at he
  simp [cutDelta, mul_ite] at he
  exact he.symm

omit [DecidableEq V] in
lemma fullL_energy (a : V → V → ℝ) (hs : ∀ x z, a x z = a z x) (f : V → ℝ) :
    (∑ x, f x * fullL a f x) = (∑ x, ∑ z, a x z * (f x - f z)^2) / 2 := by
  unfold fullL
  simp_rw [Finset.mul_sum]
  have he : (∑ x, ∑ z, f x * (a x z * (f x - f z))) =
      ∑ x, ∑ z, f z * (a x z * (f z - f x)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by rw [hs z x]
  have hh : (∑ x, ∑ z, a x z * (f x - f z)^2) =
      (∑ x, ∑ z, f x * (a x z * (f x - f z))) +
      ∑ x, ∑ z, f z * (a x z * (f z - f x)) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  rw [← he] at hh
  linarith

end KiwiLean.S0001.Cut
#print axioms KiwiLean.S0001.Cut.green_poisson
#print axioms KiwiLean.S0001.Cut.green_symmetric
#print axioms KiwiLean.S0001.Cut.sum_green_trace_bound
#print axioms KiwiLean.S0001.Cut.fullL_energy
