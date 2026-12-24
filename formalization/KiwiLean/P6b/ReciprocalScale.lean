import KiwiLean.P6b.ReciprocalDerivative

/-! The exact moving cap and the leading constant at k=t+1. The
constant exp(t/2) is obtained from the slope at the reciprocal point,
not supplied as an asymptotic hypothesis. -/
namespace KiwiLean.P6b.Reciprocal
open KiwiLean.P6a KiwiLean.P6b.Deletion Filter
open scoped Topology
noncomputable section

def scale (t : ℕ) : ℝ :=
  (2*Real.pi)^((t:ℝ)/2) * Real.sqrt ((pivot t)^(t+1))

def modelB (t : ℕ) (H : ℝ → ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  normalizer (fun _ ↦ scale t) (tangent t H) ((t:ℝ)/2) n q

/-- A_k(n) with k=t+1; the inverse natural power is k to the power -n. -/
def leading (t n : ℕ) : ℝ :=
  (2*Real.pi*n)^((t:ℝ)/2) * ((t:ℝ)+1)^(-((t:ℝ)+1)/2) *
    (((t:ℝ)+1)^n)⁻¹ * Real.exp ((t:ℝ)/2)

def shifted (t n : ℕ) := pivot t + (1-pivot t)/(n:ℝ)

variable {H : ℝ → ℝ} {t n : ℕ}

theorem scale_pos (t : ℕ) : 0 < scale t := by
  have hp := pivot_pos t
  unfold scale
  positivity

theorem scale_eq_prefactor (t : ℕ) : scale t = prefactor t (pivot t) := by
  rw [scale,prefactor,large_pivot,small_pivot,pow_succ]

theorem modelB_pos (t : ℕ) (H : ℝ → ℝ) (hn : 0 < n) (q : ℝ) : 0 < modelB t H n q :=
  mul_pos (mul_pos (scale_pos t) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _))
    (Real.exp_pos _)

theorem modelB_mono (h : Scalar.Profile H) (t n : ℕ) :
    MonotoneOn (modelB t H n) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  unfold modelB normalizer
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (tangent_anti h t hx hy hxy)
      (neg_nonpos.mpr (Nat.cast_nonneg _))))
    (mul_nonneg (scale_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem leading_form (t n : ℕ) :
    leading t n = scale t * (n:ℝ)^((t:ℝ)/2) * (pivot t)^n * Real.exp ((t:ℝ)/2) := by
  have hk : 0 ≤ (t:ℝ)+1 := by positivity
  have hs : Real.sqrt ((pivot t)^(t+1)) = ((t:ℝ)+1)^(-((t:ℝ)+1)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (pivot_pos t).le,Nat.cast_add_one,
      pivot,one_div,Real.inv_rpow hk,← Real.rpow_neg hk]
    congr 1
    ring
  have hi : (((t:ℝ)+1)^n)⁻¹ = (pivot t)^n := by rw [pivot,one_div,inv_pow]
  rw [leading,scale,hs,hi,Real.mul_rpow
    (by positivity : 0 ≤ 2*Real.pi) (Nat.cast_nonneg (α := ℝ) n)]
  ring

theorem leading_pos (t : ℕ) (hn : 0 < n) : 0 < leading t n := by
  rw [leading_form]
  have hs := scale_pos t
  have hp := pivot_pos t
  positivity

theorem shifted_tendsto (t : ℕ) : Tendsto (shifted t) atTop (𝓝 (pivot t)) := by
  have hn : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh := (hn.const_div_atTop (1-pivot t)).const_add (pivot t)
  rw [add_zero] at hh
  exact hh.congr' (Eventually.of_forall (fun _ ↦ rfl))

theorem modelB_div_leading (h : Scalar.Profile H) (t : ℕ) (hn : 0 < n) (q : ℝ) :
    modelB t H n q / leading t n =
      Real.exp (-((n:ℝ)*(tangent t H q-tangent t H (pivot t))) - (t:ℝ)/2) := by
  have he : Real.exp (-(n:ℝ)*tangent t H (pivot t)) = (pivot t)^n := by
    rw [tangent_pivot,profile_pivot h,neg_mul,← mul_neg,Real.exp_nat_mul,
      Real.exp_neg,Real.exp_log (by positivity),pivot,one_div]
  let R := scale t * (n:ℝ)^((t:ℝ)/2)
  have hr : 0 < R := mul_pos (scale_pos t) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  rw [leading_form,← he]
  change R * Real.exp (-(n:ℝ)*tangent t H q) /
    (R * Real.exp (-(n:ℝ)*tangent t H (pivot t)) * Real.exp ((t:ℝ)/2)) = _
  rw [mul_assoc R,mul_div_mul_left _ _ hr.ne',← Real.exp_add,← Real.exp_sub]
  congr 1
  ring

/-- The reciprocal normalizer at p+(1-p)/n is asymptotic to A_k(n). -/
theorem shifted_ratio (h : Scalar.Profile H) (ht : 1 ≤ t) :
    Tendsto (fun n : ℕ ↦ modelB t H n (shifted t n) / leading t n) atTop (𝓝 1) := by
  have hδ : Tendsto (fun n : ℕ ↦ (n:ℝ)*(shifted t n - pivot t)) atTop (𝓝 (1-pivot t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [shifted,add_sub_cancel_left,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  have hl := moving_taylor (m := fun n : ℕ ↦ (n:ℝ)) (x := fun _ ↦ pivot t)
    (y := shifted t) (tangent_strict h ht) tendsto_const_nhds (shifted_tendsto t) hδ
  have he := (hl.neg.sub_const ((t:ℝ)/2)).rexp
  have heq : -((1-pivot t)*(-((t:ℝ)+1)/2)) - (t:ℝ)/2 = 0 := by
    linarith only [mul_pivot t]
  rw [heq,Real.exp_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (modelB_div_leading h t hn (shifted t n)).symm

#print axioms scale_eq_prefactor
#print axioms modelB_mono
#print axioms leading_form
#print axioms shifted_ratio
end
end KiwiLean.P6b.Reciprocal
