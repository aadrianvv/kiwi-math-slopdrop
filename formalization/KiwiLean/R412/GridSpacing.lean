import KiwiLean.R412.PrivateGrid

/-!
# R412 §7: counting common-bin hits on one private grid

K below is M·C₂. A nontrivial test has a multiplier at least U/(8K)
where 2U ≥ a. Its private coefficient is uniform on a mesh of width
1/m. Counting both endpoints costs at most one extra grid point.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.PrivateGrid

variable {m : ℕ} {a K R : ℝ}

/-- The factor in the weighted-tuple argument. -/
def factor (K R a : ℝ) := if 0 < a then min 1 (40*K*R/a) else 1

theorem factor_nonneg (hK : 0 ≤ K) (hR : 0 ≤ R) : 0 ≤ factor K R a := by
  unfold factor
  split
  · exact le_min zero_le_one (by positivity)
  · exact zero_le_one

theorem factor_le_one : factor K R a ≤ 1 := by
  unfold factor
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem factor_eq_one (h : a ≤ 40*K*R) : factor K R a = 1 := by
  unfold factor
  split
  · next ha => exact min_eq_left ((le_div_iff₀ ha).mpr (by simpa using h))
  · rfl

theorem mass_le_grid (P : Fin m → Prop) : mass P ≤ m := by
  have h := card_le_univ (univ.filter P)
  rw [Fintype.card_fin] at h
  exact Nat.cast_le.mpr h

/-- A fibre need not be an interval; enclose it between its first and
last grid indices. -/
theorem fibre_count (P : Fin m → Prop) (ha : 0 ≤ a) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i j, P i → P j → a * ((j.val:ℝ) - i.val) ≤ D) :
    a * mass P ≤ a + D := by
  let S := univ.filter P
  change a * (S.card:ℝ) ≤ a + D
  rcases S.eq_empty_or_nonempty with he|hs
  · simpa [he] using add_nonneg ha hD
  let i := S.min' hs
  let j := S.max' hs
  have hh : S ⊆ Icc i j := fun k hk => mem_Icc.mpr ⟨S.min'_le k hk,S.le_max' k hk⟩
  have hc := card_le_card hh
  rw [Fin.card_Icc] at hc
  have hi : P i := (mem_filter.mp (S.min'_mem hs)).2
  have hj : P j := (mem_filter.mp (S.max'_mem hs)).2
  have hij : i ≤ j := S.min'_le j (S.max'_mem hs)
  have hc' : (S.card:ℝ) + i.val ≤ (j.val:ℝ) + 1 := by
    exact_mod_cast (show S.card + i.val ≤ j.val + 1 by omega)
  linarith [mul_le_mul_of_nonneg_left hc' ha,h i j hi hj]

/-- One conditional factor, including the 1/m lattice correction.
The large-grid assumption is stated without division, so that a = 0
is also admissible. -/
theorem bin_factor (hK : 0 ≤ K) (hR : 0 ≤ R) (hgrid : a ≤ 24*K*m*R)
    (f : Fin m → ℝ) (P : Fin m → Prop) (hbin : ∀ i j, P i → P j → |f j - f i| ≤ R)
    (hstep : 40*K*R < a → ∀ i j, a*((j.val:ℝ)-i.val) ≤ 16*K*m*|f j - f i|) :
    mass P ≤ m * factor K R a := by
  by_cases hs : 40*K*R < a
  · have ha : 0 < a := lt_of_le_of_lt (by positivity) hs
    have hc := fibre_count P ha.le (D := 16*K*m*R) (by positivity) (fun i j hi hj =>
      (hstep hs i j).trans (mul_le_mul_of_nonneg_left (hbin i j hi hj) (by positivity)))
    rw [factor,ite_eq_left ha,min_eq_right ((div_le_iff₀ ha).mpr (by linarith)),← mul_div_assoc]
    exact (le_div_iff₀ ha).mpr (by linarith)
  · rw [factor_eq_one (le_of_not_gt hs),mul_one]
    exact mass_le_grid _

theorem step_of_multiplier {U t : ℝ} (ha : 0 ≤ a)
    (hU : a ≤ 2*U) (ht : U ≤ 8*K*|t|)
    (f : Fin m → ℝ)
    (h : ∀ i j, (m:ℝ) * (f j - f i) = t*((j.val:ℝ)-i.val)) (i j : Fin m) :
    a*((j.val:ℝ)-i.val) ≤ 16*K*m*|f j - f i| := by
  have hh := congrArg abs (h i j)
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  calc
    _ ≤ a*|(j.val:ℝ)-i.val| := mul_le_mul_of_nonneg_left (le_abs_self _) ha
    _ ≤ 16*K*|t| * |(j.val:ℝ)-i.val| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = _ := by rw [mul_assoc (16*K),← hh]; ring

end KiwiLean.R412.PrivateGrid
