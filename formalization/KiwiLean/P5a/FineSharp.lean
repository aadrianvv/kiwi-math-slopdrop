module

public import KiwiLean.P5a.FineUnround
public import KiwiLean.P5a.FinePower

/-! # Sharp upper bounds for centered walks

The fine-level event now holds for every normalized law. Normalization
and the existing occupation reductions give the 3/2 exponent for all
centered finite-variance walks and the 3/4 exponent for laws with a
summable density envelope. -/

@[expose] public section
namespace KiwiLean.P5a
open Real Filter MeasureTheory ClockGrid SparseReplay
open scoped ENNReal BigOperators

set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem ClockLaw.fine_event (h : ClockLaw X μ) : FineEvent X μ := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let c := 1 + 2 * ∫ ω, |X 0 ω| ∂μ
  have hc : 1 ≤ c := le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _))
  have hi := h.square.integrable (by norm_num)
  have hc' : (∫ ω, |X 0 ω| ∂μ) ≤ c/2 := by unfold c; linarith
  have hC (x) := (clock_le hi x).trans hc'
  let V := unitVariance μ (X 0)
  let C := scanConstant μ X c
  let B := roundedBound μ X c (movingConstant μ X c) C
  let A := absBound V C
  let U := max (4*c+4) (max (B+2*A) (changeBound V C))
  have h₀ : 0 ≤ C := h.scanConstant_nonneg hc
  have hu : 4*c+4 ≤ U := le_max_left _ _
  have hb : B+2*A ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hw : changeBound V C ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have ht : Tendsto (fun N : ℕ => log (↑((2^N)^2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono log_dyadic_lower tendsto_natCast_atTop_atTop
  have hlarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/2)).comp ht)).eventually_ge_atTop (32*A)
  intro k
  refine ⟨U,by linarith only [hu,hc],?_⟩
  filter_upwards [h.fine_rounded k hc hC,h.fine_unit k hc hC,hlarge,
    eventually_ge_atTop (k+1),eventually_ge_atTop 2] with N h₁ h₂ h₃ hk hN
  let n := (2^N : ℕ)^2
  let d := N+k+1
  let r := -(2^(N+k) : ℤ)
  obtain ⟨E,hE,he⟩ := h₁
  obtain ⟨F,hF,hf⟩ := h₂
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans ?_),?_⟩
  · have hn : 4 ≤ n := (by decide : 4 ≤ ((2:ℕ)^2)^2).trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hN) 2)
    have h₄ : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4^7)
      (pow_le_pow_left₀ (by norm_num) h₄ 7)
    linarith only [hh]
  intro ω hω K W _ z hz _ i hlo hhi ho _
  have hK := clock_nonneg hi h.centered
  have hL : 1 ≤ log n := (dyadic_root_geometry hk).2.2.2.1
  have h₄ : 32*A ≤ ((2:ℝ)^i)^(1/3:ℝ) :=
    (show 32*A ≤ ((log n)^(3/2:ℝ))^(1/3:ℝ) from h₃).trans
      (rpow_le_rpow (by positivity) hlo (by norm_num))
  have ht' := he ω (fun a => hω (Or.inl a)) i hlo hhi ho z hz
  have hu' := hf ω (fun a => hω (Or.inr a)) i hlo hhi ho z hz
  have hmean (j) : (𝔼 p, density K W z n r d j p) ≤ (2:ℝ)^i :=
    (density_mean_le hK hz j).trans ho
  have hpol := hu'.estimates (by positivity) h₀ (density_nonneg hK) hmean
    (dyadic_start hN) h₄ ht' hb hw
  exact ⟨canonicalFineControl hi h.centered (zero_lt_one.trans_le hc) hc' hz.1 hu
    (canonicalNoise μ (X 0) W z n r d c) hpol⟩

theorem CenteredWalk.sharp_upper (h : CenteredWalk X μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, meanLis X μ n ≤ C * target n :=
  h.upper_of_fine fun _ hY => hY.fine_event

theorem CenteredWalk.sharp_density_upper (h : CenteredWalk X μ) {g : ℝ → ℝ≥0∞}
    (hlaw : μ.map (X 0) = volume.withDensity g)
    (hs : (∑' j : ℤ, essSup g (volume.restrict (Set.Icc (j : ℝ) (j+1)))) < ∞) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, meanLis X μ n ≤ K * √n * (log n)^(3/4:ℝ) :=
  h.density_of_fine hlaw hs fun _ hY => hY.fine_event

end KiwiLean.P5a
