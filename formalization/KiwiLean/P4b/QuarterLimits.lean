import KiwiLean.P4b.QuarterScales

/-! Conversion of the contact count inequalities to the exact exponent.
The scale k is arbitrary, so no epsilon loss survives. -/
namespace KiwiLean.P4b.Quarter
open Filter Real
open scoped Topology
noncomputable section

private theorem clocks {X : ℕ → ℝ} {a c : ℝ} (ha : 0 < a)
    (hx : ∀ᶠ m : ℕ in atTop, X m = c+a*log m) :
    Tendsto X atTop atTop ∧ Tendsto (fun m ↦ X m/log m) atTop (𝓝 a) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs : Tendsto (fun m : ℕ ↦ log m) atTop atTop := ht
  refine ⟨(tendsto_atTop_add_const_left _ c (hs.const_mul_atTop ha)).congr' (hx.mono fun _ he ↦ he.symm),?_⟩
  have hu : Tendsto (fun m : ℕ ↦ c/log m + a) atTop (𝓝 a) := by
    simpa using (hs.const_div_atTop c).add_const a
  refine hu.congr' ?_
  filter_upwards [hx,hs.eventually (eventually_gt_atTop (0:ℝ))] with m he hp
  rw [he,add_div,mul_div_cancel_right₀ _ (ne_of_gt hp)]

private theorem upper_log {a u v : ℝ} {k : ℕ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v)
    (h : u^k*(a*v)^2 ≤ 3*√(u^k)*u) :
    ((k:ℝ)/2-1)*log u ≤ 2*(-log v)+ (log 3-2*log a) := by
  have hi := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_mul ha.ne' hv.ne',
    log_mul (by positivity) hu.ne',log_mul (by norm_num) (by positivity),
    log_sqrt (by positivity),log_pow] at hi
  push_cast at hi
  linarith

private theorem lower_log {a b u v : ℝ} {k : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (h : √(u^k)*(b/2) ≤ 3*u*u^k*(v/a)^2) :
    2*(-log v) ≤ ((k:ℝ)/2+1)*log u + (log 3 - 2*log a - log (b/2)) := by
  have hi := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_sqrt (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) hu.ne',log_pow,log_pow,log_div hv.ne' ha.ne'] at hi
  push_cast at hi
  linarith

variable {p : ℝ → ℝ} {θ : ℝ}

private theorem normalized (hθ : Tendsto (fun T ↦ -log (p T)/T) atTop (𝓝 θ))
    {X : ℕ → ℝ} (hx : Tendsto X atTop atTop)
    {a : ℝ} (hc : Tendsto (fun m ↦ X m/log m) atTop (𝓝 a)) :
    Tendsto (fun m ↦ -log (p (X m))/log m) atTop (𝓝 (θ*a)) := by
  refine ((hθ.comp hx).mul hc).congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop (0:ℝ))] with m hm
  simp only [Function.comp_apply]
  rw [← mul_div_assoc,div_mul_cancel₀ _ hm.ne']

theorem squeeze (h : ContactBounds p) (hp : ∀ᶠ T in atTop, 0 < p T)
    (hθ : Tendsto (fun T ↦ -log (p T)/T) atTop (𝓝 θ)) (k : ℕ) (hk : 3 ≤ k) :
    (k:ℝ)/2-1 ≤ 2*(θ*k) ∧ 2*(θ*(k-2)) ≤ (k:ℝ)/2+1 := by
  obtain ⟨a,b,ha,hb,hc⟩ := scales h
  have hl : Tendsto (fun m : ℕ ↦ log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  let X (m : ℕ) := log (2*(m:ℝ)^k)
  let Y (m : ℕ) := log ((m:ℝ)^k/(4*(m:ℝ))^2)
  obtain ⟨hX,hx⟩ := clocks (X := X) (c := log 2) (show (0:ℝ) < k by linarith) (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    unfold X
    rw [log_mul (by norm_num) (by positivity), log_pow])
  obtain ⟨hY,hy⟩ := clocks (X := Y) (c := -(2*log 4)) (show (0:ℝ) < k-2 by linarith) (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    unfold Y
    rw [log_div (by positivity) (by positivity), log_pow,log_pow, log_mul (by norm_num) (by positivity)]
    push_cast
    ring)
  have he := hc k hk
  constructor
  · have ht := ((normalized hθ hX hx).const_mul 2).add (hl.const_div_atTop (log 3-2*log a))
    rw [add_zero] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [he,hX.eventually hp,hl.eventually (eventually_gt_atTop (0:ℝ)),
      eventually_gt_atTop (0:ℕ)] with m hm hp' hl' hm'
    have h₀ := upper_log ha (show (0:ℝ) < m by positivity) hp' hm.1
    rw [← mul_div_assoc,← add_div, le_div_iff₀ hl']
    exact h₀
  have ht := (normalized hθ hY hy).const_mul 2
  have ht' := (hl.const_div_atTop (log 3-2*log a-log (b/2))).const_add ((k:ℝ)/2+1)
  rw [add_zero] at ht'
  refine le_of_tendsto_of_tendsto ht ht' ?_
  filter_upwards [he,hY.eventually hp,hl.eventually (eventually_gt_atTop (0:ℝ)),
    eventually_gt_atTop (0:ℕ)] with m hm hp' hl' hm'
  have h₀ := lower_log ha hb (show (0:ℝ) < m by positivity) hp' hm.2
  rw [← mul_div_assoc,div_le_iff₀ hl',add_mul,div_mul_cancel₀ _ hl'.ne']
  exact h₀

theorem quarter (h : ContactBounds p) (hp : ∀ᶠ T in atTop, 0 < p T)
    (hθ : Tendsto (fun T ↦ -log (p T)/T) atTop (𝓝 θ)) : θ = 1/4 := by
  apply le_antisymm
  · by_contra! h'
    have hd : 0 < 2*θ-1/2 := by linarith
    obtain ⟨n,hn⟩ := exists_nat_gt ((1+4*θ)/(2*θ-1/2))
    have hu := squeeze h hp hθ (n+3) (by omega)
    rw [div_lt_iff₀ hd] at hn
    push_cast at hu
    linarith
  by_contra! h'
  have hd : 0 < 1/2-2*θ := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(1/2-2*θ))
  have hu := squeeze h hp hθ (n+3) (by omega)
  rw [div_lt_iff₀ hd] at hn
  push_cast at hu
  linarith

#print axioms squeeze
#print axioms quarter
end
end KiwiLean.P4b.Quarter
