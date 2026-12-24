import KiwiLean.P5a.LatticeScheme
import KiwiLean.P5a.SimpleScale

/-! Scale transfer for a fixed-radius purchase at each forest budget. -/
namespace KiwiLean.P5a.Crossing.Dual.LatticeHit
open AddSubgroup MeasureTheory ProbabilityTheory Replay Filter
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ}

set_option maxHeartbeats 1000000 in
theorem dyadic_purchase (rows : HasRows) (hx : IID X μ)
    (hcoup : ∀ K : ℝ, 0 < K → ∃ (π : Measure Proposal) (h R γ : ℝ),
      IsProbabilityMeasure π ∧ (∀ᵐ p ∂π, live p) ∧ singleLaw π = μ.map (X 0) ∧
      0 < h ∧ h ≤ R ∧ 1 ≤ R ∧ (∀ᵐ x ∂μ.map (X 0), x ∈ zmultiples h) ∧
      0 < γ ∧ Purchases π h R K γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * target n ≤ meanLis X μ n := by
  have : IsProbabilityMeasure μ := hx.indep.isProbabilityMeasure
  obtain ⟨L,c,K,hL,hc,hK,hrows⟩ := rows
  obtain ⟨π,h,R,γ,hπ,hp,he,hh,hh',hr,hx',hg,hw⟩ := hcoup K hK
  obtain ⟨U,hU,hclock⟩ := uniform_clock hp
  let A := U * R^2 * 2
  let a := γ * c
  have ha' : 0 < a := mul_pos hg hc
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (2*A/a^2))
  have hk₀ : 0 < k := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hk)
  have hbig : 2*A ≤ a^2*k := by
    rw [mul_comm (a^2)]
    exact (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hk.le)
  refine hx.lower_of_dyadic (c := a^2/(2*k)) (by positivity) hL ?_
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  filter_upwards [hrows,hlog.eventually (eventually_ge_atTop 1)] with n hrow hn
  let D := (Real.log ((2:ℝ)^n))^(3/2:ℝ)
  have hD : 1 ≤ D := Real.one_le_rpow hn (by norm_num)
  let B := ⌈2*D⌉₊
  have hB : 2*D ≤ (B:ℝ) := Nat.le_ceil _
  have hB' : 2 ≤ B := by exact_mod_cast (show (2:ℝ) ≤ B by linarith)
  have hB'' : (B:ℝ) ≤ 4*D := by
    have hu : (B:ℝ) < 2*D+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have ho := hrow B hB' hB hB'' R (R/5) hr
  let N := L*(2^n)^2
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨ht,ht'⟩ := hclock R hr N
  have htime : (∫ ω, (time R N ω : ℝ) ∂source π) ≤ A*N := by
    refine ht'.trans ?_
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
    unfold A
    rw [mul_assoc (U*R^2)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨e⟩ := lattice_scheme hx (zero_lt_one.trans_le hr) hp he hh hh' hx' hg hw ho ht htime
  have e' : Estimate (source π) X μ N (((2^n:ℕ):ℝ)*B) a 1 1 A := by
    simpa only [mul_zero,add_zero,one_mul] using e.estimate (by norm_num)
  have H := e'.lower hx ha' one_pos zero_le_one (by positivity) hN hk₀
    (by simpa only [mul_one] using hbig)
  simp only [Nat.cast_pow,Nat.cast_ofNat,mul_one] at H
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (show D ≤ (B:ℝ) by linarith) (by positivity)) (by positivity)) H

#print axioms dyadic_purchase
end
end KiwiLean.P5a.Crossing.Dual.LatticeHit
