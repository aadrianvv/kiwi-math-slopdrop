import KiwiLean.P4a.BlockRemainder
import KiwiLean.P4a.BlockGeometric
import KiwiLean.P4a.BlockTail

/-! Exponential convergence of the perturbed ordered products. The limit
is explicitly a sum of operators with the same right factor. -/
namespace KiwiLean.P4a.BlockProduct

open Finset
open scoped BigOperators
noncomputable section

variable {S : Type*} [NormedRing S] [CompleteSpace S]

def projectedLimit (A P : S) (E : ℕ → S) : S :=
  P + ∑' j, product (fun k => A + E k) j * E j * P

theorem norm_projectedLimit_sub_sum (A P : S) (E : ℕ → S) {M D a : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (ha : 0 ≤ a) (ha' : a < 1)
    (hU : ∀ j, ‖product (fun k => A + E k) j‖ ≤ M)
    (hE : ∀ j : ℕ, ‖E j‖ ≤ D * a^j) (n : ℕ) :
    ‖projectedLimit A P E - projectedSum A P E n‖ ≤
      (M * D * ‖P‖) * a^n * (1-a)⁻¹ := by
  rw [projectedLimit, projectedSum, add_sub_add_left_eq_sub]
  refine norm_geometric_tail (by positivity) ha ha' ?_ n
  intro j
  calc
    ‖(product (fun k => A + E k) j * E j) * P‖ ≤
        (M * (D * a^j)) * ‖P‖ := by
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul (hU j) (hE j) (norm_nonneg _) hM)) (norm_nonneg _))
    _ = _ := by ring

theorem exponential_limit (A P : S) (E : ℕ → S) {M D C a b ρ : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hρ : 0 < ρ) (hr : ρ < 1) (haρ : a < ρ) (hbρ : b ≤ ρ)
    (hU : ∀ j, ‖product (fun k => A + E k) j‖ ≤ M)
    (hE : ∀ j : ℕ, ‖E j‖ ≤ D * a^j)
    (hA : ∀ j : ℕ, ‖A^j-P‖ ≤ C * b^j) :
    ∃ B ≥ 0, ∀ n : ℕ, 0 < n →
      ‖product (fun j => A + E j) n - projectedLimit A P E‖ ≤ B * ρ^n := by
  have ha' := haρ.trans hr
  have hia : 0 ≤ (1-a)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr ha'.le)
  have hic : 0 ≤ (1-a/ρ)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one hρ).mpr haρ.le))
  refine ⟨C + M*D*C*(1-a/ρ)⁻¹ / ρ + M*D*‖P‖*(1-a)⁻¹, by positivity, ?_⟩
  intro n hn
  have hep := norm_sub_projectedSum_le A P E hM hD hC ha hb hU hE hA n
  have hsum := geometric_convolution ha hb hρ haρ hbρ n
  have ht := norm_projectedLimit_sub_sum A P E hM hD ha ha' hU hE n
  have hρn : ρ^(n-1) = ρ^n / ρ := by
    conv_rhs => rw [show n = (n-1)+1 by omega, pow_succ]
    exact (mul_div_cancel_right₀ _ hρ.ne').symm
  have hsplit : product (fun j => A + E j) n - projectedLimit A P E =
      (product (fun j => A + E j) n - projectedSum A P E n) -
        (projectedLimit A P E - projectedSum A P E n) := by abel
  rw [hsplit]
  refine (norm_sub_le _ _).trans ((add_le_add hep ht).trans ?_)
  calc
    _ ≤ C*ρ^n + M*D*C*(ρ^(n-1)*(1-a/ρ)⁻¹) +
        M*D*‖P‖*ρ^n*(1-a)⁻¹ := by
      refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbρ _) hC)
        (mul_le_mul_of_nonneg_left hsum (by positivity))) ?_
      gcongr
    _ = _ := by rw [hρn, div_eq_mul_inv, div_eq_mul_inv]; ring

end
end KiwiLean.P4a.BlockProduct

#print axioms KiwiLean.P4a.BlockProduct.norm_projectedLimit_sub_sum
#print axioms KiwiLean.P4a.BlockProduct.exponential_limit
