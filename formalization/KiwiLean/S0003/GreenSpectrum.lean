import KiwiLean.S0003.GreenMinimum
import KiwiLean.S0003.SpectralComparison

/-! Spectral transfer of Green-energy estimates. The duality
identity is explicit. It states that the Green minimum over
mixtures of local probability laws is the reciprocal of the
mean-zero unit-trace capacity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Green
open Rayleigh

lemma ratio_error {z h δ ρ : ℝ} (n : 0 ≤ z) (q : 0 ≤ ρ) (r : δ ≤ 1/2)
    (e : |h-1| ≤ δ) (a : z*h ≤ 1) (b : 1 ≤ z*(h+ρ)) :
    |z-1| ≤ 2*δ + ρ := by
  obtain ⟨l,u⟩ := abs_le.mp e
  have P := (abs_nonneg _).trans e
  have H := mul_le_mul_of_nonneg_left (show 1/2 ≤ h by linarith) n
  have L : z ≤ 2 := by linarith
  apply abs_le.mpr
  constructor
  · rcases le_total z 1 with t|t
    · nlinarith [mul_nonneg n (show 0 ≤ 1+δ-h by linarith)]
    linarith
  nlinarith [mul_nonneg n (show 0 ≤ h-(1-δ) by linarith)]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : Form F) (K : Submodule ℝ F)

lemma spectral_error (a : admissible Q K) {T E δ : ℝ} (t : 0 < T)
    (dual : capacity Q K * E = 1) (e : |T*E-1| ≤ δ) (r : δ ≤ 1/2) :
    |Q.V * bottom Q K / T - 1| ≤ 2*δ + T/(Q.V*Q.g) := by
  have p := Q.vol
  have g := Q.gap
  have c := capacity_nonneg Q K a
  have v : 0 < E := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos c h]
  obtain ⟨L,U⟩ := spectral_comparison Q K a
  have N : 0 ≤ bottom Q K := (by positivity : 0 ≤ capacity Q K / Q.V /
    (1+capacity Q K / (Q.V*Q.g))).trans L
  apply ratio_error (h := T*E) (by positivity) (by positivity) r e
  · have H := mul_le_mul_of_nonneg_right ((le_div_iff₀ p).mp U) v.le
    rw [dual] at H
    exact le_trans (le_of_eq (by field_simp)) H
  have d : 0 < 1+capacity Q K / (Q.V*Q.g) := by positivity
  have H := mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mp ((div_le_iff₀ d).mp L)) v.le
  rw [dual] at H
  refine H.trans (le_of_eq ?_)
  rw [mul_right_comm _ Q.V E,mul_assoc _ _ E,show (1+capacity Q K/(Q.V*Q.g))*E = E+1/(Q.V*Q.g) by
    rw [add_mul,one_mul,div_mul_eq_mul_div,dual]]
  field_simp

variable {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : ι → Type*} {C : ι → ℝ}
    {G : (∀ i, Ω i) → ι → ι → ℝ} {η B : ℝ}

theorem separated_spectrum (a : admissible Q K)
    (H : Comparison Ω C G η B) (b : 0 ≤ B) (n : 0 ≤ η)
    (dual : capacity Q K * minimumEnergy G = 1)
    (small : η + B*(∑ i, C i) ≤ 1/2) :
    |Q.V * bottom Q K / (∑ i, C i) - 1| ≤
      2*(η + B*(∑ i, C i)) + (∑ i, C i)/(Q.V * Q.g) := by
  have p := sum_pos C H.positive
  exact spectral_error Q K a p dual
    (H.additive_error b n (by linarith [mul_nonneg b p.le])) small

end Green
end KiwiLean.S0003
