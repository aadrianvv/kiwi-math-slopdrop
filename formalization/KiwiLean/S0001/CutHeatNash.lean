import KiwiLean.S0001.CutGreenGap

/-! The Green pointwise energy estimate implies the needed nonlinear density
bound directly. In particular S0001 §2 needs no heat-kernel spectral
expansion for the Nash smoothing step. -/

open scoped BigOperators
open Finset
noncomputable section
namespace KiwiLean.S0001.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma bilinear_shift_energy (a : V → V → ℝ) (hs : ∀ x z, a x z = a z x)
    (f : V → ℝ) (c : ℝ) :
    bilinear a (fun x ↦ f x - c) (fun x ↦ f x - c) = bilinear a f f := by
  rw [fullL_bilinear a hs, fullL_bilinear a hs]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring

/-- For every density f of total mass one, (‖f‖²₂−1)² ≤ H_s E(f).
    This is already sufficient, with margin, for the Riccati inequality of
    the smoothing argument. -/
theorem density_nash_green (a : V → V → ℝ) (w : V → ℝ) (h : V → V → ℝ)
    (ha : ∀ x z, 0 ≤ a x z) (hs : ∀ x z, a x z = a z x)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (H : ℝ) (h0 : ∀ y x, 0 ≤ h y x) (hH : ∀ y x, h y x ≤ H)
    (hd : ∀ y, dirichlet a w (h y) y)
    (f : V → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∑ x, w x * f x = 1) :
    ((∑ x, w x * (f x)^2) - 1)^2 ≤ H * bilinear a f f := by
  let v : ℝ := ∑ x, w x * (f x)^2
  have hn : (univ : Finset V).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    rw [hn] at hsum
    simp at hsum
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image (univ : Finset V) f hn
  have hfv : v ≤ f x := by
    calc
      _ ≤ ∑ z, w z * f z * f x := by
        apply Finset.sum_le_sum
        intro z _
        rw [pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hmax z (mem_univ z)) (mul_nonneg (hw z) (hf0 z))
      _ = _ := by rw [← Finset.sum_mul, hf1, one_mul]
  have hv : 1 ≤ v := by
    have hh : 0 ≤ ∑ z, w z * (f z - 1)^2 :=
      Finset.sum_nonneg fun z _ ↦ mul_nonneg (hw z) (sq_nonneg _)
    have he : (∑ z, w z * (f z - 1)^2) = v - 1 := by
      have hh' : (∑ z, w z * (f z - 1)^2) =
          (∑ z, w z * (f z)^2) - 2 * ∑ z, w z * f z + ∑ z, w z := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ ↦ by ring
      rw [hh', hf1, hsum]
      change v - 2 * 1 + 1 = v - 1
      ring
    rw [he] at hh
    linarith
  let g : V → ℝ := fun z ↦ f z - 1
  have hg : ∑ z, w z * g z = 0 := by
    simp [g, mul_sub, Finset.sum_sub_distrib, hf1, hsum]
  have hh := pointwise_green_energy a w h ha hs hsum hd g hg x
  rw [bilinear_shift_energy a hs f 1] at hh
  have hh' : (f x - 1)^2 ≤ H * bilinear a f f := hh.trans
    (mul_le_mul_of_nonneg_right (green_diag_bound w h x H hw hsum (h0 x) (hH x) (hd x).1).2
      (bilinear_nonnegative a ha hs f))
  calc
    _ ≤ (f x - 1)^2 := by change (v - 1)^2 ≤ _; nlinarith
    _ ≤ _ := hh'

/-- The dissipative derivative v' = -2E satisfies the desired Riccati
    bound whenever v≥4, in fact with the stronger factor 1/H_s. -/
theorem density_nash_large (a : V → V → ℝ) (w : V → ℝ) (h : V → V → ℝ)
    (ha : ∀ x z, 0 ≤ a x z) (hs : ∀ x z, a x z = a z x)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (H : ℝ) (hHpos : 0 < H) (h0 : ∀ y x, 0 ≤ h y x) (hH : ∀ y x, h y x ≤ H)
    (hd : ∀ y, dirichlet a w (h y) y)
    (f : V → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∑ x, w x * f x = 1)
    (hv : 4 ≤ ∑ x, w x * (f x)^2) :
    -2 * bilinear a f f ≤ -((∑ x, w x * (f x)^2)^2) / H := by
  have hh := density_nash_green a w h ha hs hw hsum H h0 hH hd f hf0 hf1
  apply (le_div_iff₀ hHpos).2
  let v : ℝ := ∑ x, w x * (f x)^2
  change 4 ≤ v at hv
  change (v - 1)^2 ≤ H * bilinear a f f at hh
  change (-2 * bilinear a f f) * H ≤ -(v^2)
  nlinarith [sq_nonneg (v-4)]

omit [DecidableEq V] in
lemma bilinear_transpose_energy (a : V → V → ℝ) (hb : balanced a) (f : V → ℝ) :
    bilinear (fun x z ↦ a z x) f f = bilinear a f f := by
  unfold bilinear fullL
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub, ← Finset.sum_mul]
  have he : (∑ x, f x * ((∑ z, a z x) * f x)) =
      ∑ x, f x * ((∑ z, a x z) * f x) := by
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hb x]
  simp only [Finset.sum_sub_distrib]
  rw [he]
  have hd : (∑ x, f x * ∑ z, a z x * f z) = ∑ x, f x * ∑ z, a x z * f z := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hd]

omit [DecidableEq V] in
lemma bilinear_symmetricPart_energy (a : V → V → ℝ) (hb : balanced a) (f : V → ℝ) :
    bilinear (symmetricPart a) f f = bilinear a f f := by
  have he : bilinear (symmetricPart a) f f =
      (bilinear a f f + bilinear (fun x z ↦ a z x) f f) / 2 := by
    unfold bilinear fullL symmetricPart
    simp_rw [add_div, add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib,
      div_eq_mul_inv]
    have hh (g : V → V → ℝ) : (∑ x, f x * ∑ z, g x z * 2⁻¹ * (f x - f z)) =
        (∑ x, f x * ∑ z, g x z * (f x - f z)) * 2⁻¹ := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hh a, hh (fun x z ↦ a z x)]
  rw [he, bilinear_transpose_energy a hb f]
  ring

end KiwiLean.S0001.Cut

#print axioms KiwiLean.S0001.Cut.density_nash_green
#print axioms KiwiLean.S0001.Cut.density_nash_large
#print axioms KiwiLean.S0001.Cut.bilinear_symmetricPart_energy
