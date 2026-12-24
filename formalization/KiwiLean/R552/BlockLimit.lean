import KiwiLean.R552.Bessel
import KiwiLean.R552.Imbalance
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The fixed-block scaling limit of the complete bipartite polynomial

For `z=q*t²`, a single reversed block has coefficient of `t^(2j)`
equal to `choose d j / d^j / j!`. The limiting coefficients are dominated
by the modified-Bessel series. The number of blocks is fixed.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Asymptotics
open scoped Nat Topology
namespace KiwiLean.R552.Profile

def scaled (d j : ℕ) : ℝ := ((d.choose j : ℝ) / (d : ℝ)^j) / (j ! : ℝ)

def series (d : ℕ) (t : ℝ) : ℝ := ∑ j ∈ range (d+1), scaled d j * t^(2*j)

def blockMass (q d s : ℕ) : ℝ :=
  ∑ j ∈ piAntidiag (univ : Finset (Fin q)) s, ∏ i, scaled d (j i)

lemma scaled_nonneg (d j : ℕ) : 0 ≤ scaled d j := by unfold scaled; positivity

lemma scaled_eq (d j : ℕ) :
    scaled d j = ((d.descFactorial j : ℝ) / (d : ℝ)^j) * site 0 j := by
  rw [scaled, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,site,Nat.add_zero]
  have h : (0 : ℝ) < j ! := by positivity
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  calc
    _ = ((d.choose j : ℝ) * ((d : ℝ)^j)⁻¹ * (j ! : ℝ)⁻¹) * ((j ! : ℝ) * (j ! : ℝ)⁻¹) := by
      rw [mul_inv_cancel₀ h.ne',mul_one]
    _ = _ := by ring

lemma scaled_le {d : ℕ} (hd : 0 < d) (j : ℕ) : scaled d j ≤ site 0 j := by
  rw [scaled_eq]
  apply mul_le_of_le_one_left (site_pos _ _).le
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast Nat.descFactorial_le_pow d j

theorem scaled_limit (j : ℕ) : Tendsto (fun d => scaled d j) atTop (𝓝 (site 0 j)) := by
  have hn : ∀ᶠ d : ℕ in atTop, (d : ℝ)^j ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with d hd
    positivity
  have h := (isEquivalent_iff_tendsto_one hn).mp (isEquivalent_descFactorial j)
  simpa only [scaled_eq,one_mul,Pi.div_apply] using h.mul_const (site 0 j)

lemma site_term (t : ℝ) (l j : ℕ) :
    site l j * t^(2*j) * t^l = term t j * term t (j+l) := by
  simp only [site,term,pow_add,two_mul,div_eq_mul_inv,mul_inv]
  ring

lemma series_tsum (d : ℕ) (t : ℝ) :
    series d t = ∑' j, scaled d j * t^(2*j) := by
  symm
  apply tsum_eq_sum
  intro j hj
  have hd : d < j := by simpa [mem_range] using hj
  simp [scaled,Nat.choose_eq_zero_of_lt hd]

theorem series_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun d => series d t) atTop (𝓝 (bessel 0 t)) := by
  simp_rw [series_tsum]
  refine tendsto_tsum_of_dominated_convergence (f := fun d j => scaled d j * t^(2*j))
    (bessel_sum ht 0).summable ?_ ?_
  · intro j
    rw [← site_term t 0 j,pow_zero,mul_one]
    exact (scaled_limit j).mul_const _
  · filter_upwards [eventually_gt_atTop 0] with d hd j
    rw [Real.norm_of_nonneg (mul_nonneg (scaled_nonneg _ _) (by positivity)),
      ← site_term t 0 j,pow_zero,mul_one]
    exact mul_le_mul_of_nonneg_right (scaled_le hd j) (by positivity)

theorem blockMass_limit (q s : ℕ) :
    Tendsto (fun d => blockMass q d s) atTop (𝓝 (mass (0 : Fin q → ℕ) s)) := by
  apply tendsto_finsetSum
  intro j _
  apply tendsto_finsetProd
  exact fun i _ => scaled_limit (j i)

#print axioms series_limit
#print axioms blockMass_limit

end KiwiLean.R552.Profile
