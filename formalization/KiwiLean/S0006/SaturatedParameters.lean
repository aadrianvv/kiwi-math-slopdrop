import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Numeric parameter choices for an arbitrary proportional dimension. -/
namespace KiwiLean.S0006

theorem sat_proportional_parameters (γ : ℝ) (hγ : 0<γ) (hγ' : γ<1) :
    ∃ J N : ℕ, 0<J ∧ ∃ η δ α : ℝ,
      δ=(1/8:ℝ)^J ∧ 0<δ ∧ δ≤1 ∧ η=δ^2/1000 ∧ 0<η ∧ η≤1/200 ∧
      α=1/2+100*η ∧ 1/2<α ∧ α≤1 ∧
      ∀ n≥N, 2≤n ∧ (∀ k : ℕ, (k:ℝ)≤γ*n → k≤n ∧ n≤J*(n-k)) ∧
        α/((2*n:ℕ):ℝ)<1 ∧ 2*(α*(1-δ^2))+α/((2*n:ℕ):ℝ)≤1 := by
  obtain ⟨J,hJ⟩ := exists_nat_gt ((1-γ)⁻¹)
  have hc : 0<1-γ := by linarith
  have hJ0 : 0<J := by
    have hh : 0<(J:ℝ) := (inv_pos.mpr hc).trans hJ
    exact_mod_cast hh
  have hJ1 : 1<(J:ℝ)*(1-γ) := (inv_lt_iff_one_lt_mul₀ hc).mp hJ
  let δ : ℝ := (1/8:ℝ)^J
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ' : δ≤1 := by dsimp [δ]; exact pow_le_one₀ (by norm_num) (by norm_num)
  let η : ℝ := δ^2/1000
  have hη : 0<η := by dsimp [η]; positivity
  have hη' : η≤1/200 := by
    have hh := pow_le_pow_left₀ hδ.le hδ' 2
    dsimp [η]; nlinarith
  let α : ℝ := 1/2+100*η
  have hα : 1/2<α := by dsimp [α]; linarith
  have hα' : α≤1 := by dsimp [α]; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt ((δ^2)⁻¹)
  refine ⟨J,N+2,hJ0,η,δ,α,rfl,hδ,hδ',rfl,hη,hη',rfl,hα,hα',?_⟩
  intro n hn
  have hn2 : 2≤n := by omega
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn' : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hNn : (δ^2)⁻¹ < (n:ℝ) := hN.trans_le (by exact_mod_cast (show N≤n by omega))
  have hprod : 1 < (n:ℝ)*δ^2 := (inv_lt_iff_one_lt_mul₀ (sq_pos_of_pos hδ)).mp hNn
  refine ⟨hn2,?_,?_,?_⟩
  · intro k hk
    have hkn : k≤n := by
      exact_mod_cast hk.trans (by nlinarith [mul_le_mul_of_nonneg_right hγ'.le hn0.le] : γ*(n:ℝ)≤n)
    refine ⟨hkn,?_⟩
    have hkn' : (n:ℝ)*(1-γ) ≤ ((n-k:ℕ):ℝ) := by
      rw [Nat.cast_sub hkn]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hkn' (show 0≤(J:ℝ) by positivity)
    have hh := mul_le_mul_of_nonneg_right hJ1.le hn0.le
    exact_mod_cast (show (n:ℝ)≤(J:ℝ)*((n-k:ℕ):ℝ) by nlinarith)
  · push_cast
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · have hδsq : δ^2≤1 := by nlinarith [pow_le_pow_left₀ hδ.le hδ' 2]
    have hαeq : α=1/2+δ^2/10 := by dsimp [α,η]; ring
    have hfirst : 2*(α*(1-δ^2))≤1-(4/5:ℝ)*δ^2 := by rw [hαeq]; nlinarith [sq_nonneg (δ^2)]
    have hlast : α/((2*n:ℕ):ℝ)≤δ^2/2 := by
      push_cast
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    linarith

end KiwiLean.S0006
