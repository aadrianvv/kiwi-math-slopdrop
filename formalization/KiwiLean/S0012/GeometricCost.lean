import KiwiLean.S0012.MarkerTail
import KiwiLean.S0012.GeometricSchedule
import KiwiLean.S0012.ActualOffspringLaw
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A polynomial cap suffices. No convergence rate for the truncated mean
is needed: along exact entropy depth it has the same exponential growth
rate as the full branching process. Visibility has a uniform geometrically
decreasing tail, and the rank n^4 cutoff still shields the current marker. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def baseMean : ℝ := 5/2
theorem baseMean_gt_one : 1<baseMean := by norm_num [baseMean]
theorem baseMean_pos : 0<baseMean := by norm_num [baseMean]
theorem log_baseMean_pos : 0<Real.log baseMean := Real.log_pos baseMean_gt_one

def entropyDepth (n : ℕ) := ⌊Real.log (markerDegree n : ℝ)/Real.log baseMean⌋₊

def polynomialSchedule : Schedule where
  marker := markerDegree
  cap n := n+2
  depth := entropyDepth
  far n := n^4

theorem polynomial_barrier (n : ℕ) : n^4+2 < markerDegree n := by
  by_cases hn : n=0
  · subst n; decide
  · have h1 : n^4+2≤(n+1)^4 := by
      obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hn)
      ring_nf;omega
    have h2 : (n+1)^4 ≤ (2^n)^4 := Nat.pow_le_pow_left (n.lt_two_pow_self) 4
    apply h1.trans_lt (h2.trans_lt ?_)
    rw [←pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by nlinarith [Nat.zero_le (n*n)] : n*4<(n+2)^2)

theorem polynomial_cap_lt (n : ℕ) : polynomialSchedule.cap n<polynomialSchedule.marker n := by
  have H : n+2<2^(n+2) := Nat.lt_two_pow_self
  change n+2<2^((n+2)^2)
  exact H.trans_le (Nat.pow_le_pow_right (by decide) (by nlinarith : n+2≤(n+2)^2))

theorem polynomial_censor_bounds (n j : ℕ) (hnj : n<j) (hj : j<polynomialSchedule.far n) :
    polynomialSchedule.cap n < polynomialSchedule.marker j ∧ polynomialSchedule.cap j < polynomialSchedule.marker n ∧
    polynomialSchedule.marker n ≠ polynomialSchedule.marker j := by
  change n+2<markerDegree j ∧ j+2<markerDegree n ∧ markerDegree n ≠ markerDegree j
  have hj' : j<n^4 := hj
  exact ⟨(polynomial_cap_lt n).trans (markerDegree_strictMono hnj),by linarith [polynomial_barrier n],(markerDegree_strictMono hnj).ne⟩

theorem entropyDepth_brackets (n : ℕ) : baseMean^(entropyDepth n)≤markerDegree n ∧
    (markerDegree n:ℝ)<baseMean^(entropyDepth n+1) := by
  have hp : (0:ℝ)<markerDegree n := by exact_mod_cast (by linarith [markerDegree_ge n] : 0<markerDegree n)
  have hlo := Nat.floor_le (div_nonneg (Real.log_natCast_nonneg _) log_baseMean_pos.le : 0≤Real.log (markerDegree n:ℝ)/Real.log baseMean)
  have hhi := Nat.lt_floor_add_one (Real.log (markerDegree n:ℝ)/Real.log baseMean)
  constructor
  · apply (Real.log_le_log_iff (pow_pos baseMean_pos _) hp).mp
    rw [Real.log_pow]
    exact (le_div_iff₀ log_baseMean_pos).mp hlo
  · apply (Real.log_lt_log_iff hp (pow_pos baseMean_pos _)).mp
    rw [Real.log_pow,Nat.cast_succ]; exact (div_lt_iff₀ log_baseMean_pos).mp hhi

theorem entropyDepth_le (n : ℕ) : entropyDepth n ≤ (n+2)^2 := by
  have H := (entropyDepth_brackets n).1
  have h : (2:ℝ)^(entropyDepth n)≤baseMean^(entropyDepth n) := pow_le_pow_left₀ (by norm_num) (by norm_num [baseMean]) _
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
  simpa only [markerDegree,Nat.cast_pow,Nat.cast_ofNat] using h.trans H

theorem marker_atom_mass (n : ℕ) : offspring {markerDegree n}=ENNReal.ofReal (markerProb n) := by
  rw [←degree_preserving.map_eq,Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have he : degree ⁻¹' ({markerDegree n}:Set ℕ)={n+1} := by
    ext x; exact (degree_injective.eq_iff (a:=x) (b:=n+1))
  rw [he,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

theorem rate_marker_upper (n : ℕ) : baseMean^(entropyDepth n)*offspring.real {markerDegree n} ≤ (8/7)*weight n := by
  change _*(offspring {markerDegree n}).toReal≤_
  rw [marker_atom_mass,ENNReal.toReal_ofReal (markerProb_pos n).le]
  apply (mul_le_mul_of_nonneg_right (entropyDepth_brackets n).1 (markerProb_pos n).le).trans
  rw [mul_comm]; exact (markerContribution n).2

#print axioms polynomial_censor_bounds
#print axioms rate_marker_upper
end
end KiwiLean.S0012
