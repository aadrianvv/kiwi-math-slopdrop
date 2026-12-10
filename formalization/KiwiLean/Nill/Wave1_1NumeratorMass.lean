import KiwiLean.Nill.Wave1_1FaceVolume
import Mathlib.RingTheory.PowerSeries.WellKnown

open Set Filter MeasureTheory Polynomial
open scoped Pointwise Topology Polynomial PowerSeries
namespace KiwiLean.Wave1_1

theorem binomial_shift_ratio (d i : ℕ) :
    Tendsto (fun n : ℕ => ((d+(n-i)).choose d : ℝ)/(n:ℝ)^d) atTop
      (𝓝 (1/(d.factorial:ℝ))) := by
  classical
  have hu : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hLim (k : Fin d) :
      Tendsto (fun n : ℕ => 1 + ((k.val:ℝ)+1-i)*(n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hu :
      Tendsto (fun n : ℕ => ((k.val:ℝ)+1-i)*(n:ℝ)⁻¹) atTop (𝓝 (((k.val:ℝ)+1-i)*0)))
  have hprod : Tendsto (fun n : ℕ => ∏ k : Fin d, (1 + ((k.val:ℝ)+1-i)*(n:ℝ)⁻¹))
      atTop (𝓝 1) := by
    simpa using tendsto_finsetProd _ (fun k _ => hLim k)
  have H := hprod.div_const (d.factorial:ℝ)
  apply H.congr'
  filter_upwards [eventually_ge_atTop (max i 1)] with n hn
  have hi : i ≤ n := (le_max_left _ _).trans hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast ((le_max_right i 1).trans hn)
  have hd : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  have hf : (((n-i)+1).ascFactorial d : ℝ) =
      (d.factorial:ℝ) * (((n-i)+d).choose d:ℝ) := by
    exact_mod_cast Nat.ascFactorial_eq_factorial_mul_choose (n-i) d
  have he : (((n-i)+1).ascFactorial d : ℝ) =
      ∏ k : Fin d, ((n:ℝ)-i+1+k.val) := by
    rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod,← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro k _
    push_cast [Nat.cast_sub hi]
    ring
  have hp : (∏ k : Fin d, (1+((k.val:ℝ)+1-i)*(n:ℝ)⁻¹)) =
      (∏ k : Fin d, ((n:ℝ)-i+1+k.val))/(n:ℝ)^d := by
    have hh : (∏ _k : Fin d, (n:ℝ)) = (n:ℝ)^d := by simp
    rw [← hh,← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro k _
    field_simp
    ring
  rw [hp,← he,hf,add_comm (n-i) d]
  field_simp

/-- The numerator evaluated at one is the leading count limit times the
dimension factorial. The statement uses the exact formal numerator. -/
theorem numerator_mass_from_count_limit (d : ℕ) (L : ℕ → ℝ) (V : ℝ) (p : ℝ[X])
    (hh : (p : ℝ⟦X⟧) = PowerSeries.mk L * (1-PowerSeries.X)^(d+1))
    (hL : Tendsto (fun n : ℕ => L n/(n:ℝ)^d) atTop (𝓝 V)) :
    p.eval 1 = (d.factorial:ℝ)*V := by
  classical
  let U := PowerSeries.invOneSubPow ℝ (d+1)
  have hU : ((U⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧) = (1-PowerSeries.X)^(d+1) :=
    PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ _
  have hSeries : PowerSeries.mk L = (p : ℝ⟦X⟧)*U := by
    rw [hh,← hU,mul_assoc,Units.inv_mul,mul_one]
  have hExpanded :
      (p : ℝ⟦X⟧)*U =
        ∑ i ∈ p.support, PowerSeries.C (p.coeff i) *
          (PowerSeries.X^i * (U : ℝ⟦X⟧)) := by
    have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) p.as_sum_support_C_mul_X_pow
    simp only [map_sum,map_mul,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C,Polynomial.coe_X] at h
    calc
      _ = (∑ i ∈ p.support, PowerSeries.C (p.coeff i) * PowerSeries.X^i) * (U : ℝ⟦X⟧) := by rw [← h]
      _ = _ := by simp only [Finset.sum_mul,mul_assoc]
  have hExp (n : ℕ) (hn : p.natDegree ≤ n) :
      L n = ∑ i ∈ p.support, p.coeff i * ((d+(n-i)).choose d:ℝ) := by
    have H := congrArg (PowerSeries.coeff n) hSeries
    rw [PowerSeries.coeff_mk,hExpanded,map_sum] at H
    rw [H]
    apply Finset.sum_congr rfl
    intro i hi
    have H := (Polynomial.le_natDegree_of_mem_supp i hi).trans hn
    rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',ite_eq_left H]
    simp [U,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  have hfin :
      Tendsto (fun n : ℕ => ∑ i ∈ p.support,
        p.coeff i * (((d+(n-i)).choose d:ℝ)/(n:ℝ)^d)) atTop
        (𝓝 (∑ i ∈ p.support,p.coeff i*(1/(d.factorial:ℝ)))) := by
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (binomial_shift_ratio d i)
  have ht : (fun n : ℕ => L n/(n:ℝ)^d) =ᶠ[atTop]
      (fun n => ∑ i ∈ p.support, p.coeff i * (((d+(n-i)).choose d:ℝ)/(n:ℝ)^d)) := by
    filter_upwards [eventually_ge_atTop p.natDegree] with n hn
    rw [hExp n hn,Finset.sum_div]
    simp only [mul_div_assoc]
  have H := tendsto_nhds_unique hL (hfin.congr' ht.symm)
  have he : p.eval 1 = ∑ i ∈ p.support, p.coeff i := by
    rw [Polynomial.eval_eq_sum]
    simp [Polynomial.sum]
  rw [← Finset.sum_mul,← he] at H
  have hd : (d.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  field_simp at H
  linarith

#print axioms numerator_mass_from_count_limit
end KiwiLean.Wave1_1
