module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The density and rectangle-size estimates for the transition range.
The logarithmic losses are absorbed uniformly in the chosen level x. -/
@[expose] public section

namespace KiwiLean.P16a
open Filter Real Asymptotics

private lemma density_aux {n t L U ε : ℝ} {s : ℕ}
    (ht : 0 < t) (hn : 0 < n) (hu : U = log (n/t))
    (hL : 1 ≤ L) (hU : 0 < U) (huL : U ≤ L) (hlog : 1 ≤ log U)
    (hs : 0 < s) (hcost : 4*log L ≤ ε*U)
    (hc : 2*log 4 + log 12 ≤ log L) (hc' : log 8 + 2*log s ≤ log L)
    (hc'' : log 11 + (s+1)*log 2 ≤ log L)
    (x : ℝ) (R : ℕ) (hR : (R:ℝ) ≤ 10*U) :
    let h := U/log U
    let z := 1-x+4*ε
    let ρ := exp (-(1-x+2*ε)*U)
    let τ := exp (-(x-ε)*U)
    ρ*(4*L)^2*n*τ ≤ t/(4*(2*h+1)) ∧
    4*(s:ℝ)^2 ≤ ρ*(exp (z*U)/2) ∧
    ((R/s+1:ℕ):ℝ) ≤ (ρ/2)^s * (exp ((s:ℝ)*z*U)/2) := by
  intro h z ρ τ
  have hp := zero_lt_one.trans_le hL
  have hs' : 1 ≤ (s:ℝ) := Nat.one_le_cast.mpr hs
  have hs₀ := zero_lt_one.trans_le hs'
  have hj := log_nonneg hL
  have he : 0 ≤ ε*U := by linarith only [hcost,hj]
  have hh : h ≤ L := (div_le_self hU.le hlog).trans huL
  have hh' : 0 < h := div_pos hU (zero_lt_one.trans_le hlog)
  have heρ : log ρ = -(1-x+2*ε)*U := log_exp _
  have heτ : log τ = -(x-ε)*U := log_exp _
  have hρ : 0 < ρ := exp_pos _
  have hτ : 0 < τ := exp_pos _
  refine ⟨?_,?_,?_⟩
  · have hb := log_le_log (by positivity : 0 < 4*(2*h+1))
      (show 4*(2*h+1) ≤ 12*L by linarith)
    rw [log_mul (by norm_num) hp.ne'] at hb
    rw [log_div hn.ne' ht.ne'] at hu
    rw [← log_le_log_iff (by positivity) (by positivity),log_div ht.ne' (by positivity),
      log_mul (by positivity) hτ.ne',log_mul (by positivity) hn.ne',
      log_mul hρ.ne' (by positivity),log_pow,Nat.cast_ofNat,log_mul (by norm_num) hp.ne',
      heρ,heτ]
    linarith only [hu,hcost,hb,hc]
  · have h8 : log 8 = log 4 + log 2 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
      log_pow,Nat.cast_ofNat,log_mul hρ.ne' (by positivity),log_div (exp_pos _).ne' (by norm_num),
      heρ,log_exp]
    unfold z
    linarith only [hc',hcost,hj,h8]
  · have hbound : ((R/s+1:ℕ):ℝ) ≤ 11*L := by
      have hh₁ : ((R/s:ℕ):ℝ) ≤ R := Nat.cast_le.mpr (Nat.div_le_self _ _)
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hR,hh₁,hL,huL]
    refine hbound.trans ?_
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) hp.ne',log_mul (by positivity) (by positivity),
      log_pow,log_div hρ.ne' (by norm_num),heρ,log_div (exp_pos _).ne' (by norm_num),log_exp]
    unfold z
    linarith only [hc'',hcost,hj,mul_le_mul_of_nonneg_right hs' he]

/-- At every admissible level the density threshold is compatible
with both rectangle dimensions. -/
theorem transition_density {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hj : (fun n : ℕ => log (log n)) =o[atTop] (fun n => log ((n:ℝ)/t n)))
    {s : ℕ} (hs : 0 < s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let L := log n
      let U := log ((n:ℝ)/t n)
      let h := U/log U
      ∀ x : ℝ, 0 ≤ x → x ≤ 1+ε → ∀ R : ℕ, (R:ℝ) ≤ 10*U →
        let z := 1-x+4*ε
        let ρ := exp (-(1-x+2*ε)*U)
        let τ := exp (-(x-ε)*U)
        ρ*(4*L)^2*n*τ ≤ (t n:ℝ)/(4*(2*h+1)) ∧
        4*(s:ℝ)^2 ≤ ρ*(exp (z*U)/2) ∧
        ((R/s+1:ℕ):ℝ) ≤ (ρ/2)^s * (exp ((s:ℝ)*z*U)/2) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hJ := tendsto_log_atTop.comp hl
  filter_upwards [ht,hl.eventually_ge_atTop 1,hJ.eventually_ge_atTop (exp 1),
    hJ.eventually_ge_atTop (2*log 4 + log 12),
    hJ.eventually_ge_atTop (log 8 + 2*log s),
    hJ.eventually_ge_atTop (log 11 + (s+1)*log 2),
    hj.bound (show 0 < ε/4 by positivity),hj.bound zero_lt_one]
    with n ht' hL hh hc hc' hc'' hcost hu L U h x _ _ R hR
  have ht₁ : 1 ≤ (t n:ℝ) := Nat.one_le_cast.mpr ht'.1
  have ht₀ := zero_lt_one.trans_le ht₁
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (ht'.1.trans ht'.2)
  have hu₀ : 0 ≤ U := log_nonneg ((one_le_div ht₀).mpr (Nat.cast_le.mpr ht'.2))
  have huL : U ≤ L := log_le_log (div_pos hn ht₀) (div_le_self hn.le ht₁)
  change 1 ≤ L at hL
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (log_nonneg hL),abs_of_nonneg hu₀] at hcost hu
  rw [one_mul] at hu
  have hlow : exp 1 ≤ U := hh.trans hu
  have hU := (exp_pos _).trans_le hlow
  have hlog := (le_log_iff_exp_le hU).mpr hlow
  exact density_aux ht₀ hn rfl hL hU huL hlog hs (by linarith only [hcost])
    hc hc' hc'' x R hR

end KiwiLean.P16a
