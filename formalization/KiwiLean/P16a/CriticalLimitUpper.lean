module

public import KiwiLean.P16a.Moderate

/-! Upper estimate near the dense end of the prime-support problem.
At a fixed graph length, the reservoir cutoff is quadratic in the log
deficit with a logarithmic correction. The graph length can be chosen
arbitrarily large before passing to the limit. -/
@[expose] public section

namespace KiwiLean.P16a
open Filter Real Asymptotics Topology
open scoped Nat.Prime
namespace CriticalLimit
noncomputable section

private def cutoff (a L U : ℝ) : ℝ := 1 + (a*(U+100*log L))^2 / (4*L)

variable {a ε L U Y : ℝ}

private lemma choose_length (hε : 0 < ε) :
    ∃ ℓ : ℕ, 100 ≤ ℓ ∧ (1+100/(ℓ:ℝ))^4 ≤ 1+ε/4 := by
  have ht := (((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 100).const_add 1).pow 4
  simp only [add_zero,one_pow] at ht
  obtain ⟨ℓ,hℓ,ha⟩ := ((eventually_ge_atTop (100 : ℕ)).and
    (ht.eventually_lt_const (show (1:ℝ) < 1+ε/4 by linarith))).exists
  exact ⟨ℓ,hℓ,ha.le⟩

private lemma margin (hL : 0 < L) :
    1 ≤ cutoff a L U ∧ a*(U+100*log L) ≤ 2*√(L*cutoff a L U) := by
  let u := a*(U+100*log L)
  have he : 4*(L*cutoff a L U) = 4*L + u^2 := by
    unfold cutoff u
    field_simp
  have hb : 1 ≤ cutoff a L U := le_add_of_nonneg_right (by positivity)
  have hb' : 0 < cutoff a L U := zero_lt_one.trans_le hb
  refine ⟨hb,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (2:ℝ),sq_sqrt (mul_pos hL hb').le]
  change u^2 ≤ _
  linarith only [he,hL]

private lemma cutoff_small {U : ℕ → ℝ} (a : ℝ) (hu : U =o[atTop] (fun n => log n)) :
    Tendsto (fun n : ℕ => cutoff a (log n) (U n) / log n) atTop (𝓝 0) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hj := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have hh := (hl.const_div_atTop 1).add
    ((((hu.tendsto_div_nhds_zero.add (hj.const_mul 100)).const_mul a).pow 2).div_const 4)
  simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with n hn
  change 0 < log n at hn
  simp only [Function.comp_apply,id_eq,cutoff]
  field_simp

/-- Dominate the correction 100J by (a-1) times whichever is larger
of U and √L, so that one inequality serves both ranges. -/
private lemma cutoff_bound (hL : 0 < L) (hu : 0 ≤ U) (hj : 0 ≤ log L)
    (ha : 1 ≤ a) (ha' : a^4 ≤ 1+ε/4) {X : ℝ} (hX : U ≤ X)
    (hsmall : 100*log L ≤ (a-1)*X) :
    cutoff a L U ≤ 1 + (1+ε/4) * (X^2/(4*L)) := by
  have ha₀ := zero_lt_one.trans_le ha
  have hx : U+100*log L ≤ a*X := by linarith only [hsmall,hX]
  refine add_le_add_right ?_ _
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (a*(a*X))^2 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hx ha₀.le) 2
    _ = a^4 * X^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha' (sq_nonneg _)

/-- If U is below √L the cutoff is bounded. Above √L, the extra log J
is a small fraction of log U. -/
private lemma cost (hε : 0 < ε) (hL : 0 < L) (hu : 0 ≤ U) (hj : 1 ≤ log L)
    (ha : 1 ≤ a) (ha' : a^4 ≤ 1+ε/4) (hsmall : 100*log L ≤ (a-1)*√L)
    (hlog : log (log L) ≤ ε/8 * log L)
    (hy : U^2/(4*L) ≤ Y) (hz : log (U+log L) ≤ Y) :
    max (log (U+log L)) (cutoff a L U + log (log L)) ≤ 2+ε + (1+ε/2)*Y := by
  have hY : 0 ≤ Y := le_trans (by positivity) hy
  have h₀ := mul_nonneg hε.le hY
  have hj' := zero_lt_one.trans_le hj
  refine max_le (by linarith only [hz,h₀,hε]) ?_
  rcases le_total U (√L) with h | h
  · have hb := cutoff_bound hL hu hj'.le ha ha' h hsmall
    rw [sq_sqrt hL.le,show L / (4*L) = 1/4 by field_simp] at hb
    have hh := log_le_log hj' (show log L ≤ U + log L by linarith)
    linarith only [hb,hh,hz,h₀,hε]
  · have hb := cutoff_bound hL hu hj'.le ha ha' (le_refl U)
      (hsmall.trans (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha)))
    have hh := log_le_log (sqrt_pos_of_pos hL) (show √L ≤ U + log L by linarith)
    rw [log_sqrt hL.le] at hh
    linarith only [hb, hlog, hε, mul_le_mul_of_nonneg_left hy
      (show 0 ≤ 1+ε/4 by positivity), mul_le_mul_of_nonneg_left (hh.trans hz) hε.le]

private lemma round_cost {ℓ r : ℕ} {b J : ℝ} (hu : 0 ≤ U) (hj : 1 ≤ J) (hr : 0 < r)
    (hh : r ≤ (200*(ℓ+1))^2 * ⌈100*(U+J+exp b*J)⌉₊) :
    log r ≤ log ((200*((ℓ:ℝ)+1))^2 * 201) + max (log (U+J)) (b+log J) := by
  let X := max (log (U+J)) (b+log J)
  have hj' := zero_lt_one.trans_le hj
  have h₁ : U + J ≤ exp X := (log_le_iff_le_exp (by positivity)).mp (le_max_left ..)
  have h₂ : exp b * J ≤ exp X := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_mul (exp_pos _).ne' hj'.ne',log_exp]
    exact le_max_right ..
  have hc : (⌈100*(U+J+exp b*J)⌉₊ : ℝ) ≤ 201*exp X := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 100*(U+J+exp b*J)),h₁,h₂,hu,hj]
  have hh' : (r:ℝ) ≤ (200*((ℓ:ℝ)+1))^2 * ⌈100*(U+J+exp b*J)⌉₊ := by exact_mod_cast hh
  have hh'' := hh'.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  rw [← mul_assoc] at hh''
  have := log_le_log (Nat.cast_pos.mpr hr) hh''
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at this
  exact this

end
end CriticalLimit

open CriticalLimit

/-- At every sublinear logarithmic deficit, the critical upper bound
gives the correct logarithmic upper estimate, uniformly across the
transition between the dense and quadratic regimes. -/
theorem critical_limit_upper_of_critical_upper
    (hupper : ∀ {ℓ : ℕ}, 100 ≤ ℓ → ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → π n + t < n →
      let L := Real.log n
      let J := Real.log L
      let U := Real.log ((n:ℝ)/t)
      ∀ b : ℝ, 1 ≤ b → b ≤ L/(100*(ℓ:ℝ))^2 →
      (1+100/(ℓ:ℝ))*(U+100*J) ≤ 2*Real.sqrt (L*b) →
      f (π n+t) n ≤ (200*(ℓ+1))^2 * ⌈100*(U+J+Real.exp b*J)⌉₊)
    {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ π n + t n < n)
    (hu : (fun n : ℕ => log ((n:ℝ) / t n)) =o[atTop] (fun n => log n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, log (f (π n + t n) n) ≤
      (1+ε) * max (log n * B (log (t n) / log n)) (log (log ((n:ℝ) / t n) + log (log n))) := by
  intro ε hε
  obtain ⟨ℓ,hℓ,hℓ'⟩ := choose_length hε
  have he : 0 < (ℓ:ℝ) := Nat.cast_pos.mpr (by omega)
  let a := 1+100/(ℓ:ℝ)
  let C := log ((200*((ℓ:ℝ)+1))^2 * 201)
  have ha : 1 < a := lt_add_of_pos_right _ (by positivity)
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hJ := tendsto_log_atTop.comp hL
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (show 0 < (a-1)/100 from div_pos (sub_pos.mpr ha) (by norm_num))
  have hlog := isLittleO_log_id_atTop.bound (show 0 < ε/8 by positivity)
  filter_upwards [ht,hupper hℓ,hL.eventually_gt_atTop 0,hJ.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp hJ).eventually_ge_atTop ((C+2+ε)/(ε/2)),
    hL.eventually hsmall,hJ.eventually hlog,
    (cutoff_small a hu).eventually_lt_const (show 0 < 1/(100*(ℓ:ℝ))^2 by positivity),
    hu.tendsto_div_nhds_zero.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)]
    with n htn hup hl hj hc hs hlog' hcut hq
  let L := log n
  let J := log L
  let U := log ((n:ℝ) / t n)
  let Y := max (L * B (log (t n) / L)) (log (U+J))
  change 0 < L at hl
  change 1 ≤ J at hj
  change (C+2+ε)/(ε/2) ≤ log J at hc
  change U / L < 1/2 at hq
  have hj' := zero_lt_one.trans_le hj
  obtain ⟨htn,hk⟩ := htn
  have ht' : 0 < (t n:ℝ) := Nat.cast_pos.mpr htn
  have htn' : (t n:ℝ) < n := Nat.cast_lt.mpr (by omega)
  have hU : 0 < U := log_pos ((one_lt_div ht').mpr htn')
  have hh : U^2/(4*L) ≤ Y := by
    refine le_trans ?_ (le_max_left ..)
    have hθ : log (t n) / L = 1 - U / L := by
      unfold U
      rw [log_div (ht'.trans htn').ne' ht'.ne',sub_div,div_self hl.ne',sub_sub_cancel]
    rw [hθ,show U^2/(4*L) = L*((U/L)^2/4) by field_simp]
    exact mul_le_mul_of_nonneg_left (B_near_one (div_pos hU hl) hq).1 hl.le
  have hy : log (U+J) ≤ Y := le_max_right ..
  have hjy := (log_le_log hj' (show J ≤ U+J by linarith)).trans hy
  have hc' : C+2+ε ≤ Y*(ε/2) := (div_le_iff₀ (by positivity)).mp (hc.trans hjy)
  change ‖J‖ ≤ (a-1)/100 * ‖L^((1:ℝ)/2)‖ at hs
  rw [← sqrt_eq_rpow,norm_eq_abs,norm_eq_abs,abs_of_pos hj',abs_of_nonneg (sqrt_nonneg _)] at hs
  change ‖log J‖ ≤ ε/8 * ‖J‖ at hlog'
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (log_nonneg hj),abs_of_pos hj'] at hlog'
  have hcost := cost hε hl hU.le hj ha.le hℓ' (by linarith only [hs]) hlog' hh hy
  obtain ⟨hb,hmargin⟩ := margin (a := a) (U := U) hl
  have hcub : cutoff a L U ≤ L/(100*(ℓ:ℝ))^2 := by
    rw [← div_le_div_iff_of_pos_right hl,div_right_comm L,div_self hl.ne']
    exact hcut.le
  have hf := hup (t n) htn hk (cutoff a L U) hb hcub hmargin
  have hr := round_cost hU.le hj (f_pos (by omega) hk) hf
  change _ ≤ (1+ε) * Y
  exact hr.trans (by change C + _ ≤ _; linarith only [hcost,hc'])

end KiwiLean.P16a
