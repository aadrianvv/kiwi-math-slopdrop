import KiwiLean.R411.StationaryNodes
import Mathlib.Tactic.GCongr

/-! # The nodal part of the near-region bound

Each deleted root product is at most the exponential obtained by
omitting the smallest node in the reciprocal sum. The remaining
weights sum to the logarithmic derivative exactly.
-/

noncomputable section
namespace KiwiLean.R411.Nodes
open Real Finset Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {u c : ι → ℝ} {a r t K t₀ : ℝ} {Y w : ℝ → ℝ}

/-- The first exponential in (9), for every deleted product. -/
theorem deleted_le (i j : ι) (least : ∀ l, u j ≤ u l)
    (hp : 0 ≤ t₀) (hl : t₀ ≤ t) (hu : ∀ i, t < u i) :
    Q u t * (u i/(u i-t)) ≤ exp (-(psi u 0 - 1/u j)*t₀) := by
  classical
  have ht := hp.trans hl
  have pos (l) := ht.trans_lt (hu l)
  have dp := sub_pos.mpr (hu i)
  have up := pos i
  have eq : Q u t * (u i/(u i-t)) = ∏ l ∈ univ.erase i, (1-t/u l) := by
    rw [Q,← mul_prod_erase _ _ (mem_univ i)]
    field_simp
  rw [eq]
  calc
    _ ≤ ∏ l ∈ univ.erase i, exp (-(1/u l)*t) := by
      apply Finset.prod_le_prod₀
      · intro l _
        exact (sub_nonneg.mpr (div_le_one (pos l) |>.mpr (hu l).le))
      · intro l _
        linarith [Real.add_one_le_exp (-(1/u l)*t),show 1/u l*t=t/u l by ring]
    _ ≤ _ := by
      rw [← Real.exp_sum,← Finset.sum_mul,Finset.sum_neg_distrib,neg_mul,neg_mul]
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      have sub (l) : psi u 0 - 1/u l = ∑ m ∈ univ.erase l, 1/u m := by
        simp only [psi,sub_zero]
        exact (sum_erase_eq_sub (f := fun m => 1/u m) (mem_univ l)).symm
      rw [← sub i]
      apply mul_le_mul _ hl hp
      · rw [sub i]
        exact sum_nonneg fun l _ => one_div_nonneg.mpr (pos l).le
      · exact sub_le_sub_left (one_div_le_one_div_of_le (pos j) (least i)) _

theorem nodal_sum (j : ι) (least : ∀ l, u j ≤ u l)
    (hp : 0 ≤ t₀) (hl : t₀ ≤ t) (hu : ∀ i, t < u i) (kp : 0 ≤ K)
    (coeff : ∀ i, |c i| ≤ K / u i) :
    Q u t * |∑ i, c i * (u i / (u i-t))^2| ≤
      K * exp (-(psi u 0 - 1/u j)*t₀) * psi u t := by
  have ht := hp.trans hl
  have qp := positive ht hu
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) qp.le).trans ?_
  conv_rhs => rhs; unfold psi
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have up := ht.trans_lt (hu i)
  have dp := sub_pos.mpr (hu i)
  rw [abs_mul,abs_of_nonneg (sq_nonneg (u i/(u i-t)))]
  calc
    _ ≤ Q u t * (K/u i * (u i/(u i-t))^2) := by gcongr; exact coeff i
    _ = K * (Q u t * (u i/(u i-t))) * (1/(u i-t)) := by field_simp
    _ ≤ _ := by gcongr; exact deleted_le i j least hp hl hu


theorem stationary_bound {w' R : ℝ} (j : ι) (least : ∀ l, u j ≤ u l)
    (hp : 0 ≤ t₀) (hl : t₀ ≤ t) (hu : ∀ i, t < u i) (kp : 0 ≤ K)
    (coeff : ∀ i, |c i| ≤ K / u i) (hy : HasDerivAt Y 0 t) (hw : HasDerivAt w w' t)
    (interp : (fun x => Y x / Q u x) =ᶠ[𝓝 t] ratio u c a r w)
    (rem : Q u t * |(w t + t*w')/r| ≤ R * psi u t) :
    |Y t| ≤ K * exp (-(psi u 0 - 1/u j)*t₀) + R := by
  have ht := hp.trans hl
  have qp := positive ht hu
  have pp : 0 < psi u t :=
    Finset.sum_pos (fun i _ => one_div_pos.mpr (sub_pos.mpr (hu i))) ⟨j,mem_univ _⟩
  apply le_of_mul_le_mul_right _ pp
  rw [add_mul]
  have hh := abs_sub (-(∑ i, c i * (u i / (u i-t))^2)) ((w t+t*w')/r)
  rw [← stationary ht hu hy hw interp, abs_div, abs_mul, abs_of_pos pp, abs_of_pos qp,
    abs_neg,div_le_iff₀ qp, mul_comm _ (Q u t),mul_add] at hh
  exact hh.trans (add_le_add (nodal_sum j least hp hl hu kp coeff) rem)

#print axioms nodal_sum
#print axioms stationary_bound
end KiwiLean.R411.Nodes
