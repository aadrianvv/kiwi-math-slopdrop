import KiwiLean.S0012.RelativeRate
import KiwiLean.S0012.StarBinomial

/-! True censored success probability at an actual growing star. The
Bonferroni and censor losses together cost at most a polynomial times
2⁻ⁿ. No quantitative speed for convergence of the capped mean is needed. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def cappedAverage (n : ℕ) := cappedMeanReal offspring (n+2)
def successProb (n : ℕ) := (gw offspring).real (polynomialSchedule.capEligible n)
def expectedChildren (n : ℕ) : ℝ := (markerDegree n : ℝ)*successProb (n+1)
def minimumChildren (n : ℕ) := ⌊expectedChildren n/2⌋₊

theorem successProb_le_one (n : ℕ) : successProb n≤1 := measureReal_le_one

theorem cappedAverage_bounds (n : ℕ) : 0≤cappedAverage n ∧ cappedAverage n≤baseMean := by
  refine ⟨?_,(capped_first_moment_convergence offspring baseMean_pos.le offspringMean_actual).1 _⟩
  unfold cappedAverage cappedMeanReal
  apply Finset.sum_nonneg;intro k _;exact mul_nonneg measureReal_nonneg (Nat.cast_nonneg k)

theorem cappedAverage_tendsto : Tendsto cappedAverage atTop (𝓝 baseMean) :=
  (capped_first_moment_convergence offspring baseMean_pos.le offspringMean_actual).2.comp (tendsto_add_atTop_nat 2)

theorem simple_censor_budget (n : ℕ) :
    (n+2:ℕ)*offspring.real {markerDegree n}*
      (∑ i∈Finset.range (entropyDepth n),cappedAverage n^i) +
      (entropyDepth n:ℝ)*(n+2:ℕ)*(polynomialSchedule.nearTail offspring n).toReal ≤
      5*((n:ℝ)+2)^7*weight n := by
  let L:=entropyDepth n
  let p:=offspring.real {markerDegree n}
  let a:=cappedAverage n
  let b:ℝ:=(n:ℝ)+2
  have hb : 1≤b := by dsimp [b];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0≤p := measureReal_nonneg
  have hw := (weight_pos n).le
  have hL : (L:ℝ)≤b^2 := by dsimp [L,b];exact_mod_cast entropyDepth_le n
  have hsum : (∑ i∈Finset.range L,a^i) ≤ (L:ℝ)*baseMean^L := by
    calc
      _ ≤ ∑ _i∈Finset.range L,baseMean^L := by
        apply Finset.sum_le_sum;intro i hi
        exact (pow_le_pow_left₀ (cappedAverage_bounds n).1 (cappedAverage_bounds n).2 _).trans
          (pow_le_pow_right₀ baseMean_gt_one.le (Finset.mem_range.mp hi).le)
      _ = _ := by simp [nsmul_eq_mul]
  have hU : baseMean^L*p≤(8/7)*weight n := rate_marker_upper n
  have hU0 : 0≤baseMean^L*p := mul_nonneg (pow_nonneg baseMean_pos.le _) hp
  have hT := nearTail_poly n
  have h4 : (n:ℝ)^4≤b^4 := pow_le_pow_left₀ (Nat.cast_nonneg n) (by dsimp [b];linarith) _
  have h37 : b^3≤b^7 := pow_le_pow_right₀ hb (by decide)
  simp only [Nat.cast_add,Nat.cast_ofNat]
  change b*p*(∑ i∈Finset.range L,a^i) + (L:ℝ)*b*_≤_
  calc
    _ ≤ b*p*((L:ℝ)*baseMean^L) + (L:ℝ)*b*((n:ℝ)^4*(3*weight n)) := by gcongr
    _ = b*(L:ℝ)*(baseMean^L*p)+(L:ℝ)*b*(n:ℝ)^4*(3*weight n) := by ring
    _ ≤ b*b^2*((8/7)*weight n)+b^2*b*b^4*(3*weight n) := by gcongr
    _ ≤ 5*b^7*weight n := by
      have H1:=mul_le_mul_of_nonneg_right h37 hw
      have H2:=mul_nonneg (pow_nonneg (by linarith : 0≤b) 7) hw
      nlinarith only [H1,H2]

theorem successProb_lower : ∀ᶠ n in atTop,
    offspring.real {markerDegree n}*cappedAverage n^entropyDepth n/2 ≤ successProb n := by
  have hlim := (shifted_polynomial_weight 7).const_mul 5
  rw [mul_zero] at hlim
  have he : ∀ᶠ n : ℕ in atTop,5*((n:ℝ)+2)^7*weight n<1/2 := by
    simpa only [mul_assoc] using hlim.eventually_lt_const (by norm_num : (0:ℝ)<1/2)
  filter_upwards [he] with n hn
  have h := polynomialSchedule.actual_censored_probability offspring n (entropyDepth n) le_rfl (polynomial_censor_bounds n)
  let X:=offspring.real {markerDegree n}*cappedAverage n^entropyDepth n
  let L:=((n+2:ℕ):ℝ)*offspring.real {markerDegree n}*(∑ i∈Finset.range (entropyDepth n),cappedAverage n^i)
    +(entropyDepth n:ℝ)*((n+2:ℕ):ℝ)*(polynomialSchedule.nearTail offspring n).toReal
  change X*(1-L) ≤ successProb n at h
  have hl : L≤1/2 := (simple_censor_budget n).trans hn.le
  have hh : 0≤X := mul_nonneg measureReal_nonneg (pow_nonneg (cappedAverage_bounds n).1 _)
  apply le_trans _ h
  change X/2 ≤ X*(1-L)
  nlinarith only [mul_nonneg hh (sub_nonneg.mpr hl)]

theorem rate_marker_lower (n : ℕ) : weight n/baseMean ≤ baseMean^(entropyDepth n)*offspring.real {markerDegree n} := by
  have hp : 0≤offspring.real {markerDegree n} := measureReal_nonneg
  have ha : offspring.real {markerDegree n}=markerProb n := by
    rw [Measure.real,marker_atom_mass,ENNReal.toReal_ofReal (markerProb_pos n).le]
  have h := mul_le_mul_of_nonneg_right (entropyDepth_brackets n).2.le hp
  rw [pow_succ] at h
  apply (div_le_iff₀ baseMean_pos).mpr
  rw [ha] at h ⊢
  nlinarith [(markerContribution n).1]

theorem successProb_ge_relative : ∀ᶠ n in atTop,
    weight n/(2*baseMean)*(cappedAverage n/baseMean)^((n+2)^2) ≤ successProb n := by
  filter_upwards [successProb_lower] with n hn
  have ha:=cappedAverage_bounds n
  have hr : 0≤cappedAverage n/baseMean := div_nonneg ha.1 baseMean_pos.le
  have hr1 : cappedAverage n/baseMean ≤ 1 := (div_le_one baseMean_pos).mpr ha.2
  have hp : (cappedAverage n/baseMean)^((n+2)^2) ≤ (cappedAverage n/baseMean)^entropyDepth n :=
    pow_le_pow_of_le_one hr hr1 (entropyDepth_le n)
  apply le_trans _ hn
  calc
    _ ≤ (weight n/baseMean)*(cappedAverage n/baseMean)^entropyDepth n/2 := by
      have := mul_le_mul_of_nonneg_left hp (div_nonneg (weight_pos n).le baseMean_pos.le)
      rw [show weight n/(2*baseMean)=weight n/baseMean/2 from by field_simp [baseMean_pos.ne'] <;> ring]
      linarith only [this]
    _ ≤ (baseMean^entropyDepth n*offspring.real {markerDegree n})*(cappedAverage n/baseMean)^entropyDepth n/2 := by
      gcongr
      exact rate_marker_lower n
    _ = _ := by rw [div_pow];field_simp [baseMean_pos.ne']

theorem successProb_eventually_pos : ∀ᶠ n in atTop, 0<successProb n := by
  filter_upwards [successProb_ge_relative,cappedAverage_tendsto.eventually_const_lt baseMean_pos] with n H ha
  exact lt_of_lt_of_le (mul_pos (div_pos (weight_pos n) (mul_pos (by norm_num) baseMean_pos)) (pow_pos (div_pos ha baseMean_pos) _)) H

theorem actual_star_failure (n : ℕ) (h : 0<expectedChildren n) :
    Measure.infinitePi (fun _ : ℕ=>gw offspring)
      {X | (starChildren (polynomialSchedule.capEligible (n+1)) (markerDegree n) X).card < minimumChildren n} ≤
      ENNReal.ofReal (4/expectedChildren n) :=
  star_failure_budget (gw offspring) (polynomialSchedule.measurableSet_eligible (polynomialSchedule.measurableSet_censoredOK _) _)
    _ _ h (Nat.floor_le (div_nonneg h.le (by norm_num)))

#print axioms successProb_ge_relative
#print axioms actual_star_failure
end
end KiwiLean.S0012
