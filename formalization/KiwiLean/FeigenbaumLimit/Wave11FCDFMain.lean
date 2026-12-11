import KiwiLean.FeigenbaumLimit.Wave11FCDFJump

namespace KiwiLean.Wave11F
open Matrix KiwiLean.Feigenbaum Filter
open scoped BigOperators Topology
noncomputable section

theorem cdf_nonneg (n : ℕ) (x : ℝ) : 0≤cdf n x := by unfold cdf; positivity

theorem cdf_le_one (n : ℕ) (x : ℝ) : cdf n x≤1 := by
  rw [cdf_as_sum]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  have H := Finset.sum_le_sum (s:=(Finset.univ : Finset (Vert n))) (fun i _ =>
    (show (if feigEigs n i≤x then (1:ℝ) else 0)≤1 by split <;> norm_num))
  simpa [Vert] using H

theorem cdf_monotone (n : ℕ) : Monotone (cdf n) := by
  intro x y h
  rw [cdf_as_sum,cdf_as_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun i _ => by
    by_cases H : feigEigs n i≤x
    · simp [H,H.trans h]
    · simp [H]; split <;> norm_num)

theorem cdf_eventually_zero (n : ℕ) : ∀ᶠ t : ℝ in atBot,cdf n t=0 := by
  obtain ⟨i,_,h⟩ := Finset.exists_min_image Finset.univ (feigEigs n) (Finset.univ_nonempty (α:=Vert n))
  filter_upwards [eventually_lt_atBot (feigEigs n i)] with t ht
  rw [cdf_as_sum]
  have E : ∀ j,¬feigEigs n j≤t := fun j => not_le_of_gt (ht.trans_le (h j (Finset.mem_univ _)))
  simp [E]

theorem cdf_eventually_one (n : ℕ) : ∀ᶠ t : ℝ in atTop,cdf n t=1 := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (feigEigs n) (Finset.univ_nonempty (α:=Vert n))
  filter_upwards [eventually_ge_atTop (feigEigs n i)] with t ht
  rw [cdf_as_sum]
  have E : ∀ j,feigEigs n j≤t := fun j => (h j (Finset.mem_univ _)).trans ht
  simp only [E,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Vert,Fintype.card_fin,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  exact div_self (by positivity)

theorem limitCDF_monotone : Monotone limitCDF :=
  fun x y h => le_of_tendsto_of_tendsto (cdf_tendsto x) (cdf_tendsto y)
    (Eventually.of_forall (fun n => cdf_monotone n h))

theorem limitCDF_tails :
    Tendsto limitCDF atBot (𝓝 0) ∧ Tendsto limitCDF atTop (𝓝 1) := by
  constructor <;> rw [Metric.tendsto_nhds]
  · intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (cdfRate_zero.eventually_lt_const hε)
    filter_upwards [cdf_eventually_zero N] with x hx
    rw [Real.dist_eq]
    have H := cdf_limit_uniform_bound N x
    rw [hx] at H
    exact H.trans_lt (hN N le_rfl)
  · intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (cdfRate_zero.eventually_lt_const hε)
    filter_upwards [cdf_eventually_one N] with x hx
    rw [Real.dist_eq]
    have H := cdf_limit_uniform_bound N x
    rw [hx] at H
    exact H.trans_lt (hN N le_rfl)

/-- The actual Feigenbaum empirical adjacency spectra converge uniformly to
a continuous CDF at the explicit rate five times two to the minus n. -/
theorem feigenbaum_cdf_limit :
    ∃ H : ℝ → ℝ, Continuous H ∧ Monotone H ∧ Tendsto H atBot (𝓝 0) ∧ Tendsto H atTop (𝓝 1) ∧
      ∀ n t,|H t-cdf n t|≤5*(1/2)^n :=
  ⟨limitCDF,limitCDF_continuous,limitCDF_monotone,limitCDF_tails.1,limitCDF_tails.2,cdf_limit_uniform_bound⟩

#print axioms feigenbaum_cdf_limit
end
end KiwiLean.Wave11F
