import KiwiLean.R199.MertensHarmonic

/-!
# The ordered-pair integral at the Hall–Montgomery cutoff

In logarithmic coordinates u = log t / log a the model integral is
∫₁ᴮ log(1+B−u) du/u. Its primitive is
(log u)²/2 − H((1+B−u)/u) where H' = log(t)/(1+t).
The reciprocal identity H(B)+H(1/B)=(log B)²/2 then evaluates it at 2H(B).
-/

namespace KiwiLean.R199.Hall

open Finset Real MeasureTheory Mertens
noncomputable section

def H (x : ℝ) := ∫ t : ℝ in 1..x, log t / (t+1)

private theorem deriv_H {x : ℝ} (h : 0 < x) :
    HasDerivAt H (log x / (x+1)) x := by
  let f := fun t : ℝ => log t / (t+1)
  have hc : ∀ t ∈ Set.Ioi (0:ℝ), ContinuousAt f t := by
    intro t ht
    have hp : 0 < t := ht
    exact (continuousAt_log hp.ne').div (continuousAt_id.add continuousAt_const) (by
      change t+1 ≠ 0; positivity)
  have hi : IntervalIntegrable f volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht' : 0 < t := lt_of_lt_of_le (lt_min zero_lt_one h) ht.1
    exact (hc t ht').continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hc x h) (hc x h)

private theorem deriv_log_sq {x : ℝ} (hp : 0 < x) :
    HasDerivAt (fun t => (log t)^2/2) (log x / x) x := by
  convert ((hasDerivAt_log hp.ne').pow 2).div_const 2 using 1
  norm_num
  ring

theorem H_inv {B : ℝ} (hB : 1 ≤ B) :
    H B + H B⁻¹ = (log B)^2/2 := by
  let G := fun t : ℝ => H t + H t⁻¹ - (log t)^2/2
  have hd (t : ℝ) (ht : t ∈ Set.uIcc 1 B) : HasDerivAt G 0 t := by
    rw [Set.uIcc_of_le hB] at ht
    have tp := zero_lt_one.trans_le ht.1
    have hv := (deriv_H (inv_pos.mpr tp)).comp t (hasDerivAt_inv tp.ne')
    convert ((deriv_H tp).add hv).sub (deriv_log_sq tp) using 1 <;> try rfl
    rw [Real.log_inv]
    field_simp
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ)) hd
    intervalIntegrable_const
  have e : G 1 = 0 := by simp [G,H]
  rw [e,sub_zero] at eq
  have z : G B = 0 := eq.symm.trans (by simp)
  exact sub_eq_zero.mp z

private def primitive (B u : ℝ) := (log u)^2/2 - H ((1+B-u)/u)

private theorem deriv_primitive {B u : ℝ} (hu : 0 < u) (hv : 0 < 1+B-u) :
    HasDerivAt (primitive B) (log (1+B-u) / u) u := by
  have hi := hasDerivAt_id' u
  have hdiv := ((hi.const_sub (1+B)).div hi hu.ne')
  have hh := (deriv_H (div_pos hv hu)).comp (h := fun t => (1+B-t)/t) u hdiv
  convert (deriv_log_sq hu).sub hh using 1 <;> try rfl
  rw [log_div hv.ne' hu.ne']
  have hb : 0 < 1+B := by linarith
  field_simp
  ring

def kernel (a B t : ℝ) := log (1+B-log t/log a)

private theorem log_bounds {a b B t : ℝ} (ha : 1 < a) (hb : log b / log a = B)
    (ht : t ∈ Set.Icc a b) :
    1 ≤ log t / log a ∧ log t / log a ≤ B := by
  have ap := zero_lt_one.trans ha
  have tp := ap.trans_le ht.1
  have lp := log_pos ha
  exact ⟨(one_le_div lp).mpr (log_le_log ap ht.1),
    (div_le_div_of_nonneg_right (log_le_log tp ht.2) lp.le).trans_eq hb⟩

private theorem kernel_deriv {a b B t : ℝ} (ha : 1 < a) (hb : log b / log a = B)
    (ht : t ∈ Set.Icc a b) :
    HasDerivAt (kernel a B) (-(t⁻¹ / log a)/(1+B-log t/log a)) t := by
  have tp := (zero_lt_one.trans ha).trans_le ht.1
  exact (((hasDerivAt_log tp.ne').div_const (log a)).const_sub (1+B)).log
    (show 1+B-log t/log a ≠ 0 by linarith [(log_bounds ha hb ht).2])

private theorem kernel_integral {a b B : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hb : log b / log a = B) :
    ∫ t in a..b, kernel a B t * (t⁻¹/log t) = 2 * H B := by
  have la := log_pos ha
  have l₁ : log a/log a = 1 := div_self la.ne'
  have hB := (log_bounds ha hb (Set.right_mem_Icc.mpr hab)).1.trans_eq hb
  have ht (t : ℝ) (h : t ∈ Set.Icc a b) : 1 < t := ha.trans_le h.1
  have tp (t : ℝ) (h : t ∈ Set.Icc a b) := (zero_lt_one.trans (ht t h)).ne'
  let u := fun t => log t / log a
  have hd (t : ℝ) (h : t ∈ Set.uIcc a b) :
      HasDerivAt (primitive B ∘ u) (kernel a B t * (t⁻¹ / log t)) t := by
    rw [Set.uIcc_of_le hab] at h
    obtain ⟨lo,hi⟩ := log_bounds ha hb h
    have hu : HasDerivAt u (t⁻¹/log a) t := (hasDerivAt_log (tp t h)).div_const _
    have du := deriv_primitive (zero_lt_one.trans_le lo)
      (show 0 < 1+B-log t/log a by linarith)
    convert du.comp t hu using 1
    unfold kernel
    have lt := log_pos (ht t h)
    field_simp
  have hc : ContinuousOn (fun t : ℝ => kernel a B t * (t⁻¹/log t)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    have hk : ContinuousOn (kernel a B) (Set.Icc a b) :=
      fun x hx => (kernel_deriv ha hb hx).continuousAt.continuousWithinAt
    exact hk.mul ((continuousOn_id.inv₀ tp).div (continuousOn_id.log tp)
      fun t h => (log_pos (ht t h)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  change primitive B (log b / log a) - primitive B (log a / log a) = _
  rw [hb,l₁,primitive,primitive,add_sub_cancel_right,one_div,log_one,div_one,
    add_sub_cancel_left]
  linarith [H_inv hB]

theorem kernel_test {a b B : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hb : log b / log a = B) :
    |(∑ p ∈ primes a b, kernel a B p * (p:ℝ)⁻¹) - 2*H B| ≤ 16/log a * log B := by
  have la := log_pos ha
  have ht (t : ℝ) (h : t ∈ Set.Icc a b) := ha.trans_le h.1
  have tp (t : ℝ) (h : t ∈ Set.Icc a b) := (zero_lt_one.trans (ht t h)).ne'
  have pos (t : ℝ) (h : t ∈ Set.Icc a b) : 1 ≤ 1+B-log t/log a := by
    linarith [(log_bounds ha hb h).2]
  have hc : ContinuousOn (deriv (kernel a B)) (Set.Icc a b) := by
    have cu := (continuousOn_id.log tp).div_const (log a)
    have h : ContinuousOn (fun t : ℝ => -(t⁻¹ / log a)/(1+B-log t/log a)) (Set.Icc a b) :=
      ((continuousOn_id.inv₀ tp).div_const _).neg.div (continuousOn_const.sub cu)
        (fun t h => (zero_lt_one.trans_le (pos t h)).ne')
    exact h.congr (fun t h => (kernel_deriv ha hb h).deriv)
  have hd (x : ℝ) (h : x ∈ Set.Icc a b) : deriv (kernel a B) x ≤ 0 := by
    rw [(kernel_deriv ha hb h).deriv]
    have xp := zero_lt_one.trans (ht x h)
    exact div_nonpos_of_nonpos_of_nonneg (by simpa using
      (show (0:ℝ) ≤ x⁻¹/log a by positivity)) (zero_le_one.trans (pos x h))
  have est := harmonic_test ha hab (f := kernel a B)
    (fun x hx => (kernel_deriv ha hb hx).differentiableAt) hc
    (fun x hx => log_nonneg (pos x hx)) hd
  rw [kernel_integral ha hab hb,show kernel a B a = log B by
    rw [kernel,div_self la.ne',add_sub_cancel_left]] at est
  exact est

end
end KiwiLean.R199.Hall
