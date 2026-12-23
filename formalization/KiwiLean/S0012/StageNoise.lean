import KiwiLean.S0012.StageRayMass

/-! The geometric tremble is paid at most the deterministic depth budget
at each completed stage. This leaves an annealed positive mass of
successful rays uniformly in the number of stages. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def noiseLoss (n : ℕ) : ℝ := ((entropyDepth (n+1):ℝ)+1)*noise (n+1)

theorem noiseLoss_nonneg (n : ℕ) : 0≤noiseLoss n := mul_nonneg (by positivity) (noise_pos _).le

theorem summable_noiseLoss : Summable noiseLoss := by
  let a:ℝ:=1/2
  have ha : ‖a‖<1 := by norm_num [a,Real.norm_eq_abs]
  have h0:=summable_pow_mul_geometric_of_norm_lt_one 0 ha
  have h1:=summable_pow_mul_geometric_of_norm_lt_one 1 ha
  have h2:=summable_pow_mul_geometric_of_norm_lt_one 2 ha
  have H := (h2.add (h1.mul_left 6)).add (h0.mul_left 10)
  apply Summable.of_nonneg_of_le noiseLoss_nonneg _ H
  intro n
  have hD : (entropyDepth (n+1):ℝ)≤((n:ℝ)+3)^2 := by exact_mod_cast entropyDepth_le (n+1)
  have hn : noise (n+1)≤a^n := pow_le_pow_of_le_one (by norm_num [a]) (by norm_num [a]) (by omega)
  change _ ≤ ((n:ℝ)^2*a^n+6*((n:ℝ)^1*a^n))+10*((n:ℝ)^0*a^n)
  have hb:=mul_le_mul (add_le_add_left hD 1) hn (noise_pos _).le (by positivity)
  dsimp only [noiseLoss];apply hb.trans;apply le_of_eq;ring

theorem one_sub_pow_le (x : ℝ) (hx : 0≤x) (hx1 : x≤1) (k : ℕ) : 1-x^k≤(k:ℝ)*(1-x) := by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [pow_succ,Nat.cast_succ];nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (n:=k) hx hx1)) (sub_nonneg.mpr hx1)]

theorem stageKeep_real (n : ℕ) : (stageKeep n).toReal=(1-noise (n+1))^(entropyDepth (n+1)+1) := by
  rw [stageKeep,ENNReal.toReal_pow,keep,ENNReal.toReal_ofReal (sub_nonneg.mpr (noise_lt_one _).le)]

theorem stageKeep_one (n : ℕ) : stageKeep n≤1 := pow_le_one₀ (bot_le) (keep_le_one _)
theorem stageKeep_deficit (n : ℕ) : 1-(stageKeep n).toReal≤noiseLoss n := by
  rw [stageKeep_real]
  simpa only [sub_sub_cancel,Nat.cast_succ,noiseLoss] using one_sub_pow_le (1-noise (n+1)) (sub_nonneg.mpr (noise_lt_one _).le)
    (sub_le_self _ (noise_pos _).le) (entropyDepth (n+1)+1)

theorem eventual_keep_budget : ∀ᶠ n in atTop,∀ k : ℕ,(1/2:ℝ≥0∞)≤keepingProduct k n := by
  have ht := tendsto_sum_nat_add noiseLoss
  have htail : ∀ᶠ n : ℕ in atTop, (∑' i : ℕ,noiseLoss (n+i))<1/2 := by
    simpa only [Nat.add_comm] using ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)
  filter_upwards [htail] with n hn
  let f:=fun i=> (stageKeep (n+i)).toReal
  have h0 (i):0≤f i:=ENNReal.toReal_nonneg
  have h1 (i):f i≤1:=by simpa [f] using ENNReal.toReal_mono ENNReal.one_ne_top (stageKeep_one (n+i))
  intro k
  have hf:=product_deficit_le f h0 h1 k
  have hbudget : (∑ i∈Finset.range k,(1-f i))≤ ∑' i : ℕ,noiseLoss (n+i) := by
    apply (Finset.sum_le_sum (fun i _=>stageKeep_deficit (n+i))).trans
    have H : Summable (fun i : ℕ=>noiseLoss (n+i)) := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff n).mpr summable_noiseLoss
    exact H.sum_le_tsum _ (fun i _=>noiseLoss_nonneg (n+i))
  have hP : keepingProduct k n≠∞ := ENNReal.prod_ne_top (fun i _ => ne_top_of_le_ne_top ENNReal.one_ne_top (stageKeep_one _))
  apply (ENNReal.toReal_le_toReal (by norm_num) hP).mp
  rw [keepingProduct,ENNReal.toReal_prod]
  norm_num;linarith

#print axioms summable_noiseLoss
#print axioms eventual_keep_budget
end
end KiwiLean.S0012
