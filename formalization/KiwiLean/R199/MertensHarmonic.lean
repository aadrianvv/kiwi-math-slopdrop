import KiwiLean.R199.AbelCompare
import KiwiLean.R199.MertensFirst
import KiwiLean.R199.DivisorVariance

/-!
# R199: harmonic prime sums and decreasing test functions

On every interval 1 < a ≤ b the error in replacing the reciprocal
prime mass of (a,b] by log(log b / log a) is at most 8/log a. A
nonnegative decreasing C¹ test against the same measure costs at most
16 f(a) / log a.
-/

namespace KiwiLean.R199.Mertens

open Finset Real MeasureTheory
noncomputable section

def primes (a b : ℝ) := (Nat.primesLE ⌊b⌋₊).filter fun p : ℕ => a < (p:ℝ)

theorem mem_primes {a b : ℝ} {p : ℕ} :
    p ∈ primes a b ↔ p.Prime ∧ a < p ∧ (p:ℝ) ≤ b := by
  rw [primes,mem_filter,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,h.2,(Nat.le_floor_iff' h.1.2.ne_zero).mp h.1.1⟩,
    fun h => ⟨⟨Nat.le_floor h.2.2,h.1⟩,h.2.1⟩⟩

private def supported (c : ℕ → ℝ) (n : ℕ) := if n.Prime then c n else 0

private theorem cum_supported (c : ℕ → ℝ) (x : ℝ) :
    cum (supported c) x = ∑ n ∈ Nat.primesLE ⌊x⌋₊, c n := by
  rw [cum]
  simp only [supported,← sum_filter]
  exact sum_congr (by ext; simp [Nat.mem_primesLE]) (fun _ _ => rfl)

private theorem test_supported (c : ℕ → ℝ) (f : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * supported c n) = ∑ p ∈ primes a b, f p * c p := by
  simp only [supported,mul_ite,mul_zero,← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  rw [mem_filter,mem_Ioc,Nat.floor_lt ha,primes,mem_filter,Nat.mem_primesLE]
  tauto

private theorem loglog_diff {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, (log t)⁻¹ * t⁻¹ = log (log b / log a) := by
  have pos (x : ℝ) (hx : x ∈ Set.uIcc a b) : 1 < x := by
    rw [Set.uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have tp (x : ℝ) (hx : x ∈ Set.uIcc a b) : x ≠ 0 :=
    (zero_lt_one.trans (pos x hx)).ne'
  have lp (x : ℝ) (hx : x ∈ Set.uIcc a b) : log x ≠ 0 := (log_pos (pos x hx)).ne'
  have hd (x : ℝ) (hx : x ∈ Set.uIcc a b) :
      HasDerivAt (fun t => log (log t)) ((log x)⁻¹*x⁻¹) x := by
    rw [mul_comm,← div_eq_mul_inv]
    exact (hasDerivAt_log (tp x hx)).log (lp x hx)
  have hc : ContinuousOn (fun t : ℝ => (log t)⁻¹*t⁻¹) (Set.uIcc a b) :=
    ((continuousOn_id.log tp).inv₀ lp).mul (continuousOn_id.inv₀ tp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
    log_div (log_pos (ha.trans_le hab)).ne' (log_pos ha).ne']

theorem harmonic {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    |mass (primes a b) - log (log b / log a)| ≤ 8/log a := by
  let c := supported (fun n => log n / n)
  let f := fun t : ℝ => (log t)⁻¹
  have pos (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 < x := ha.trans_le hx.1
  have tp (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (zero_lt_one.trans (pos x hx)).ne'
  have lp (x : ℝ) (hx : x ∈ Set.Icc a b) : log x ≠ 0 := (log_pos (pos x hx)).ne'
  have hfd (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt f (-x⁻¹/(log x)^2) x :=
    (hasDerivAt_log (tp x hx)).inv (lp x hx)
  have hfc : ContinuousOn (deriv f) (Set.Icc a b) :=
    (((continuousOn_id.inv₀ tp).neg).div ((continuousOn_id.log tp).pow 2)
      (fun x hx => pow_ne_zero _ (lp x hx))).congr (fun x hx => (hfd x hx).deriv)
  have hfn (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 ≤ f x :=
    inv_nonneg.mpr (log_pos (pos x hx)).le
  have dec (x : ℝ) (hx : x ∈ Set.Icc a b) : deriv f x ≤ 0 := by
    rw [(hfd x hx).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (inv_nonneg.mpr (zero_lt_one.trans (pos x hx)).le)) (sq_nonneg _)
  have approx (x : ℝ) (hx : x ∈ Set.Icc a b) : |cum c x - log x| ≤ 4 := by
    rw [cum_supported]
    exact weighted_bound (pos x hx).le
  have ha' := (zero_lt_one.trans ha).le
  have est := abel_compare c ha' hab (fun x hx => (hfd x hx).differentiableAt)
    hfc hfn dec (g := log) (g' := fun t => t⁻¹) (fun x hx => hasDerivAt_log (tp x hx))
    (continuousOn_id.inv₀ tp) approx
  unfold c f at est
  rw [test_supported _ (fun x : ℝ => (log x)⁻¹) ha',loglog_diff ha hab] at est
  have he : (∑ p ∈ primes a b, (log p)⁻¹*(log p / p)) = mass (primes a b) := by
    refine sum_congr rfl fun p hp => ?_
    have h := (log_pos (ha.trans (mem_primes.mp hp).2.1)).ne'
    rw [← mul_div_assoc,inv_mul_cancel₀ h,one_div]
  rw [he] at est
  exact est.trans_eq (by ring)

theorem harmonic_test {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf' : ContinuousOn (deriv f) (Set.Icc a b))
    (hf0 : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    (hdec : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0) :
    |(∑ p ∈ primes a b, f p * (p:ℝ)⁻¹) - ∫ t in a..b, f t * (t⁻¹ / log t)| ≤
      16/log a * f a := by
  let c := supported (fun n => (n:ℝ)⁻¹)
  let g := fun t : ℝ => log (log t) - log (log a) + cum c a
  have pos (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 < x := ha.trans_le hx.1
  have tp (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (zero_lt_one.trans (pos x hx)).ne'
  have lp (x : ℝ) (hx : x ∈ Set.Icc a b) : log x ≠ 0 := (log_pos (pos x hx)).ne'
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt g (x⁻¹/log x) x :=
    (((hasDerivAt_log (tp x hx)).log (lp x hx)).sub_const _).add_const _
  have hc : ContinuousOn (fun t => t⁻¹/log t) (Set.Icc a b) :=
    (continuousOn_id.inv₀ tp).div (continuousOn_id.log tp) lp
  have ha' := (zero_lt_one.trans ha).le
  have approx (x : ℝ) (hx : x ∈ Set.Icc a b) : |cum c x - g x| ≤ 8/log a := by
    have d : cum c x - cum c a = mass (primes a x) := by
      unfold c
      rw [cum_supported,cum_supported]
      have e : Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊a⌋₊ = primes a x := by
        ext p
        rw [mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,primes,mem_filter,
          Nat.mem_primesLE,← Nat.floor_lt ha']
        by_cases hp : p.Prime <;> simp [hp]
      rw [← e,mass,sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hx.1))]
    unfold g
    rw [show cum c x - (log (log x) - log (log a) + cum c a) =
      (cum c x - cum c a) - (log (log x) - log (log a)) by ring,d,
      ← log_div (lp x hx) (log_pos ha).ne']
    exact harmonic ha hx.1
  have est := abel_compare c ha' hab hf hf' hf0 hdec hd hc approx
  unfold c at est
  rw [test_supported _ _ ha'] at est
  exact est.trans_eq (by ring)

end
end KiwiLean.R199.Mertens
