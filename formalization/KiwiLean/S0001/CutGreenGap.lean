import KiwiLean.S0001.CutGreen
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-! Spectral-gap/Poincaré part of S0001 §2 from the checked reversible Green
kernel. The proof uses the energy Cauchy–Schwarz inequality directly, without
invoking a spectral theorem. -/
open scoped BigOperators
open Finset
noncomputable section
namespace KiwiLean.S0001.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

def bilinear (a : V → V → ℝ) (f g : V → ℝ) : ℝ :=
  ∑ x, f x * fullL a g x

omit [DecidableEq V] in
lemma fullL_bilinear (a : V → V → ℝ) (hs : ∀ x z, a x z = a z x) (f g : V → ℝ) :
    bilinear a f g = (∑ x, ∑ z, a x z * (f x - f z) * (g x - g z)) / 2 := by
  unfold bilinear fullL
  simp_rw [Finset.mul_sum]
  have he : (∑ x, ∑ z, f x * (a x z * (g x - g z))) =
      ∑ x, ∑ z, f z * (a x z * (g z - g x)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by rw [hs z x]
  have hh : (∑ x, ∑ z, a x z * (f x - f z) * (g x - g z)) =
      (∑ x, ∑ z, f x * (a x z * (g x - g z))) +
      ∑ x, ∑ z, f z * (a x z * (g z - g x)) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  rw [← he] at hh
  linarith

omit [DecidableEq V] in
lemma bilinear_nonnegative (a : V → V → ℝ) (ha : ∀ x z, 0 ≤ a x z)
    (hs : ∀ x z, a x z = a z x) (f : V → ℝ) : 0 ≤ bilinear a f f := by
  unfold bilinear
  rw [fullL_energy a hs]
  apply div_nonneg
  · exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun z _ ↦
      mul_nonneg (ha x z) (sq_nonneg _)
  · norm_num

omit [DecidableEq V] in
lemma bilinear_CS (a : V → V → ℝ) (ha : ∀ x z, 0 ≤ a x z)
    (hs : ∀ x z, a x z = a z x) (f g : V → ℝ) :
    (bilinear a f g)^2 ≤ bilinear a f f * bilinear a g g := by
  let r : V × V → ℝ := fun p ↦ a p.1 p.2 * (f p.1 - f p.2) * (g p.1 - g p.2)
  let F : V × V → ℝ := fun p ↦ a p.1 p.2 * (f p.1 - f p.2)^2
  let G : V × V → ℝ := fun p ↦ a p.1 p.2 * (g p.1 - g p.2)^2
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (V × V))
    (r := r) (f := F) (g := G)
    (fun p _ ↦ mul_nonneg (ha p.1 p.2) (sq_nonneg _))
    (fun p _ ↦ mul_nonneg (ha p.1 p.2) (sq_nonneg _))
    (fun p _ ↦ by unfold r F G; ring_nf; exact le_rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hc
  change (∑ x, ∑ z, a x z * (f x - f z) * (g x - g z))^2 ≤
    (∑ x, ∑ z, a x z * (f x - f z)^2) * ∑ x, ∑ z, a x z * (g x - g z)^2 at hc
  rw [fullL_bilinear a hs f g]
  unfold bilinear
  rw [fullL_energy a hs f, fullL_energy a hs g]
  nlinarith

lemma green_energy_identity (a : V → V → ℝ) (w : V → ℝ) (h : V → V → ℝ)
    (hb : balanced a) (hsum : ∑ x, w x = 1)
    (hd : ∀ y, dirichlet a w (h y) y) (f : V → ℝ) (y : V) :
    bilinear a f (fun x ↦ greenKernel w h x y) = f y - ∑ x, w x * f x := by
  unfold bilinear
  simp_rw [green_poisson a w h hb hsum hd, mul_sub, Finset.sum_sub_distrib]
  have he : (∑ x, f x * cutDelta y x) = f y := by simp [cutDelta, mul_ite]
  rw [he]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- A pointwise version of the gap estimate: squared centered value is
    bounded by the Green diagonal times Dirichlet energy. -/
lemma pointwise_green_energy (a : V → V → ℝ) (w : V → ℝ) (h : V → V → ℝ)
    (ha : ∀ x z, 0 ≤ a x z) (hs : ∀ x z, a x z = a z x)
    (hsum : ∑ x, w x = 1) (hd : ∀ y, dirichlet a w (h y) y)
    (f : V → ℝ) (hf : ∑ x, w x * f x = 0) (y : V) :
    (f y)^2 ≤ greenKernel w h y y * bilinear a f f := by
  have hb : balanced a := fun x ↦ Finset.sum_congr rfl fun z _ ↦ hs x z
  have hh := bilinear_CS a ha hs f (fun x ↦ greenKernel w h x y)
  rw [green_energy_identity a w h hb hsum hd f y, hf, sub_zero] at hh
  rw [green_energy_identity a w h hb hsum hd (fun x ↦ greenKernel w h x y) y,
    green_has_zero_mean w h y hsum, sub_zero] at hh
  rwa [mul_comm] at hh

/-- Exact Poincaré estimate with the maximum reversible hitting-time bound H.
    In weighted L² language the mean-zero spectral gap is at least 1/H. -/
theorem green_poincare (a : V → V → ℝ) (w : V → ℝ) (h : V → V → ℝ)
    (ha : ∀ x z, 0 ≤ a x z) (hs : ∀ x z, a x z = a z x)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (H : ℝ) (h0 : ∀ y x, 0 ≤ h y x) (hH : ∀ y x, h y x ≤ H)
    (hd : ∀ y, dirichlet a w (h y) y) (f : V → ℝ) (hf : ∑ x, w x * f x = 0) :
    (∑ x, w x * (f x)^2) ≤ H * bilinear a f f := by
  have hh := pointwise_green_energy a w h ha hs hsum hd f hf
  have htrace := sum_green_trace_bound w h H hw hsum h0 hH (fun y ↦ (hd y).1)
  have he := bilinear_nonnegative a ha hs f
  calc
    _ ≤ ∑ y, w y * (greenKernel w h y y * bilinear a f f) :=
      Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hh y) (hw y)
    _ = (∑ y, w y * greenKernel w h y y) * bilinear a f f := by
      simp_rw [← mul_assoc, ← Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right htrace he

/-- Every mean-zero nonzero eigenfunction satisfies the asserted spectral-gap
    bound. The Poisson rate form is weighted by the actual mass w. -/
theorem green_eigenvalue_gap (a : V → V → ℝ) (w : V → ℝ) (h : V → V → ℝ)
    (ha : ∀ x z, 0 ≤ a x z) (hs : ∀ x z, a x z = a z x)
    (hw : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (H : ℝ) (hHpos : 0 < H) (h0 : ∀ y x, 0 ≤ h y x)
    (hH : ∀ y x, h y x ≤ H) (hd : ∀ y, dirichlet a w (h y) y)
    (f : V → ℝ) (hf : ∑ x, w x * f x = 0) (hn : ∃ x, f x ≠ 0)
    (l : ℝ) (heig : ∀ x, fullL a f x = l * w x * f x) :
    1 / H ≤ l := by
  have hh := green_poincare a w h ha hs (fun x ↦ (hw x).le) hsum H h0 hH hd f hf
  let A := ∑ x, w x * (f x)^2
  have hA : 0 < A := by
    apply Finset.sum_pos'
    · exact fun x _ ↦ mul_nonneg (hw x).le (sq_nonneg _)
    · obtain ⟨x, hx⟩ := hn
      exact ⟨x, mem_univ x, mul_pos (hw x) (sq_pos_of_ne_zero hx)⟩
  have heB : bilinear a f f = l * A := by
    unfold bilinear A
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [heig x]; ring
  rw [heB] at hh
  change A ≤ H * (l * A) at hh
  have hh' : 1 ≤ H * l := by
    apply le_of_mul_le_mul_right _ hA
    linarith
  apply (div_le_iff₀ hHpos).2
  linarith

end KiwiLean.S0001.Cut
#print axioms KiwiLean.S0001.Cut.green_poincare
#print axioms KiwiLean.S0001.Cut.green_eigenvalue_gap
