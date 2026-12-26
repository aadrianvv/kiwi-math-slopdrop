import KiwiLean.R033.CenteredStationaryLower
import KiwiLean.R033.SechRate
import KiwiLean.P4b.PersistenceRate

/-! Ordinary iid Kac polynomials have the stationary four-window
lower exponent under the logarithmic second moment hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem centered_power_lower (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν)
    (G : PathLaw stationary) {β : ℝ} (rate : HasRate G.samples G.μ β)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → (n:ℝ)^(-(4*β+ε)) ≤
      (Measure.infinitePi (fun _ : ℕ => ν)).real (negativeDegree n) := by
  obtain ⟨b,bp,lower⟩ := centered_stationary_lower ν H m0 m2 hg mom G
  let T := fun n : ℕ => log (n:ℝ)
  let p := survival G.samples G.μ
  have ht : Tendsto T atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have up := (rate.2.comp ht).eventually_lt_const (show β < β+ε/8 by linarith)
  have pay : Tendsto (fun n => exp (-(ε/2)*T n)) atTop (𝓝 0) := by
    refine tendsto_exp_atBot.comp ?_
    exact ht.const_mul_atTop_of_neg (by linarith)
  filter_upwards [up,ht.eventually rate.1,ht.eventually_gt_atTop 0,lower,
    pay.eventually_le_const bp,eventually_ge_atTop 4] with n lup ps tp h price hn
  intro even
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  change -log (p (T n))/(T n) < β+ε/8 at lup
  have l : -(β+ε/8)*T n ≤ log (p (T n)) := by linarith only [(div_lt_iff₀ tp).1 lup]
  have P : exp (-(β+ε/8)*T n) ≤ p (T n) :=
    (exp_le_exp.mpr l).trans_eq (exp_log ps)
  have short : log (terminalScale n) - log 2 ≤ T n := by
    have cap : terminalScale n ≤ n := by
      unfold terminalScale
      exact_mod_cast (show terminalCut n + 2 ≤ n by unfold terminalCut; omega)
    exact (sub_le_self _ (log_nonneg (by norm_num))).trans
      (log_le_log (by unfold terminalScale; positivity) cap)
  have anti : Antitone p := fun s t hst => measureReal_mono
    (fun _ hw u hu => hw u ⟨hu.1,hu.2.trans hst⟩)
  apply le_trans _ (h even)
  rw [rpow_def_of_pos np]
  calc
    exp (log (n:ℝ)* -(4*β+ε)) = exp (-(ε/2)*T n) * (exp (-(β+ε/8)*T n))^4 := by
      rw [←Real.exp_nat_mul,←Real.exp_add]
      congr 1
      unfold T
      push_cast
      ring
    _ ≤ _ := mul_le_mul price (pow_le_pow_left₀ (exp_pos _).le (P.trans (anti short)) 4)
      (by positivity) bp.le

#print axioms centered_power_lower
end KiwiLean.R033
