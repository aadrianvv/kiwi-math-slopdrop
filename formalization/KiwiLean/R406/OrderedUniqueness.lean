import KiwiLean.R406.CountAverage

/-! Two quantized zero sequences differ only by a dilation. A nonzero
extreme logarithmic discrepancy changes one of the common phase targets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set MeasureTheory Real Filter
open scoped ENNReal Topology ComplexConjugate

private theorem peak_index {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    {i : ℕ} (hi : 0 < u i) :
    ∃ k j, (∀ n, u n ≤ u k) ∧ u j < u k := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds hi))
  let s := Finset.range (N+i+1)
  have hi' : i ∈ s := Finset.mem_range.mpr (by omega)
  obtain ⟨k,-,hk⟩ := Finset.exists_max_image s u ⟨i,hi'⟩
  refine ⟨k,N,fun n => ?_, (hN N le_rfl).trans_le (hk i hi')⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).le.trans (hk i hi')
  · exact hk n (Finset.mem_range.mpr (by omega))

namespace Quantized
variable {E F : ℕ → ℝ}

theorem log_law (p : Quantized E) {b C : ℝ} (cp : 0 < C)
    (est : ∀ s, |count E s - C * exp (b*s)| ≤ 5/7) :
    Tendsto (fun n : ℕ => log C + b * log (E n) - log ((n:ℝ)+1)) atTop (𝓝 0) := by
  have B : Tendsto (fun n : ℕ => (5/7 : ℝ) / (n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have T : Tendsto (fun n : ℕ => C * exp (b*log (E n)) / (n+1)) atTop (𝓝 1) := by
    have H (n : ℕ) := abs_le.mp (est (log (E n)))
    have e (n : ℕ) : count E (log (E n)) = n+1 := p.count_zero n
    simp only [e] at H
    have L := tendsto_const_nhds (x := (1:ℝ)) |>.sub B
    have U := tendsto_const_nhds (x := (1:ℝ)) |>.add B
    rw [sub_zero] at L
    rw [add_zero] at U
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le L U (fun n => ?_) (fun n => ?_)
    · have h := H n
      field_simp
      linarith
    · have h := H n
      field_simp
      linarith
  have R := T.log one_ne_zero
  rw [log_one] at R
  apply R.congr
  intro n
  rw [log_div (mul_pos cp (exp_pos _)).ne' (by positivity),log_mul cp.ne' (exp_pos _).ne',
    log_exp]

theorem compare (p : Quantized E) (q : Quantized F)
    {b A : ℝ} (bp : 0 < b)
    (h : Tendsto (fun n => A + b * (log (E n) - log (F n))) atTop (𝓝 0)) (i : ℕ) :
    A + b * (log (E i) - log (F i)) ≤ 0 := by
  by_contra! hi
  obtain ⟨k,j,hk,hj⟩ := peak_index h hi
  have H (n : ℕ) : F k / F n ≤ E k / E n := by
    rw [← log_le_log_iff (div_pos (q.pos _) (q.pos _)) (div_pos (p.pos _) (p.pos _)),
      log_div (q.pos _).ne' (q.pos _).ne',log_div (p.pos _).ne' (p.pos _).ne']
    exact le_of_mul_le_mul_left (by linarith [hk n] :
      b * (log (F k) - log (F n)) ≤ b * (log (E k) - log (E n))) bp
  have T : F k / F j < E k / E j := by
    rw [← log_lt_log_iff (div_pos (q.pos _) (q.pos _)) (div_pos (p.pos _) (p.pos _)),
      log_div (q.pos _).ne' (q.pos _).ne',log_div (p.pos _).ne' (p.pos _).ne']
    exact lt_of_mul_lt_mul_left (by linarith :
      b * (log (F k) - log (F j)) < b * (log (E k) - log (E j))) bp.le
  exact lt_irrefl _ (hasSum_lt (fun n => strictMono_phase.monotone (H n))
    (strictMono_phase T) (q.target k) (p.target k))

theorem dilation (p : Quantized E) (q : Quantized F) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, E n = c * F n := by
  obtain ⟨b,C,bp,cp,hb,ec⟩ := p.asymptotic
  obtain ⟨a,D,ap,dp,ha,ed⟩ := q.asymptotic
  obtain rfl := hb.unique ha phaseDensity_kernel bp.le ap.le
  have H := (p.log_law cp ec).sub (q.log_law dp ed)
  rw [sub_zero] at H
  have L : Tendsto (fun n => log C - log D + b * (log (E n) - log (F n))) atTop (𝓝 0) :=
    H.congr fun n => by ring
  have U : Tendsto (fun n => log D - log C + b * (log (F n) - log (E n))) atTop (𝓝 0) := by
    have J := L.neg
    rw [neg_zero] at J
    exact J.congr fun n => by ring
  refine ⟨exp ((log D - log C)/b),exp_pos _,fun n => ?_⟩
  have R : (log D - log C)/b = log (E n) - log (F n) := by
    apply (div_eq_iff bp.ne').mpr
    linarith [p.compare q bp L n,q.compare p bp U n]
  rw [R,exp_sub,exp_log (p.pos _),exp_log (q.pos _),div_mul_cancel₀ _ (q.pos _).ne']

#print axioms dilation
end Quantized
end KiwiLean.R406
