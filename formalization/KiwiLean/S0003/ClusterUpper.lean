import KiwiLean.S0003.PolarTests

/-! Uniform upper bound for the sum of the separated group capacities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Polar
open Arrangement Real MeasureTheory

variable {α : Type*} {d : ℕ} {u B ζ : ℝ}

lemma support_upper (A : Chart d) (Y : Finset (Coord d)) (hd : 3 ≤ d)
    (b : ∀ x ∈ cluster Y, ‖embed (A x)‖ ≤ B) :
    supportMean A Y ≤ B := by
  let inst : NeZero d := ⟨by omega⟩
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := B)
    (Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (endpoints _ _).2]
      apply Finset.sup'_le
      exact fun x hx => (le_abs_self _).trans ((dot_bound θ _).trans (b x hx)))).trans
  rw [probReal_univ,mul_one]

lemma cluster_upper (A : Chart d) (Y : Finset (Coord d)) (hd : 3 ≤ d)
    (h : 1 ≤ u) (g : 4*B ≤ u) (z : 0 ≤ ζ) (a : ζ ≤ B)
    (v : |clusterError d B| + betaRate d * B ≤ u)
    (b : ∀ x ∈ cluster Y, ‖embed (A x)‖ ≤ B) :
    clusterCapacity A Y u ζ ≤ 2 := by
  have p := zero_lt_one.trans_le h
  have E := (abs_le.mp (cluster_variation A Y hd p g z a b)).2
  have e := (div_le_iff₀ p).mpr ((le_abs_self (clusterError d B)).trans
    (le_mul_of_one_le_right (abs_nonneg _) h))
  have K := mul_le_mul_of_nonneg_left (show supportMean A Y - ζ ≤ B by
    linarith [support_upper A Y hd b]) (betaRate_pos hd).le
  apply le_of_mul_le_mul_left _ p
  linarith

def scaledCaps (s : Finset α) (D : α → Chart d) (Y : s → Finset (Coord d))
    (u ζ κ r : ℝ) (i : s) := κ * r^(d-2) * clusterCapacity (D i) (Y i) u ζ

lemma scaled_cost (s : Finset α) (D : α → Chart d) (Y : s → Finset (Coord d))
    {κ r : ℝ} (kp : 0 < κ) (rp : 0 < r) :
    (∑ i, scaledCaps s D Y u ζ κ r i) * u / (κ*r^(d-2)) = totalCost s D Y u ζ := by
  simp only [totalCost,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold scaledCaps
  field_simp

end KiwiLean.S0003.Polar
