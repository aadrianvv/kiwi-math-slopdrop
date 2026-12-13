import KiwiLean.P6a.Entropy
import KiwiLean.P6b.DeletionTaylor

/-! P6b, reciprocal densities k=t+1. The comparison entropy agrees with
the actual P6a profile on the right, and has affine slope -k/2 on the
left. Its deletion multiplier has exactly one contact with the identity. -/
namespace KiwiLean.P6b.Reciprocal
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset
noncomputable section

def pivot (t : ℕ) := 1/((t:ℝ)+1)

def tangent (t : ℕ) (H : ℝ → ℝ) (q : ℝ) :=
  if q < pivot t then Real.log ((t:ℝ)+1) - ((t:ℝ)+1)/2 * (q-pivot t) else H q

def multiplier (t : ℕ) (z : ℝ) :=
  pivot t * Real.exp (((t:ℝ)+1)*z - 1)

variable {H : ℝ → ℝ} {t : ℕ} {q z : ℝ}

theorem pivot_pos (t : ℕ) : 0 < pivot t := by unfold pivot; positivity

theorem pivot_le_one (t : ℕ) : pivot t ≤ 1 :=
  (div_le_one (by positivity : 0 < (t:ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) t])

theorem pivot_upper (ht : 1 ≤ t) : pivot t < 1/(t:ℝ) :=
  one_div_lt_one_div_of_lt (Nat.cast_pos.mpr ht) (by linarith)

theorem mul_pivot (t : ℕ) : ((t:ℝ)+1)*pivot t = 1 := by
  unfold pivot
  rw [mul_div_cancel₀ _ (by positivity : (t:ℝ)+1 ≠ 0)]

theorem profile_pivot (h : Scalar.Profile H) (t : ℕ) :
    H (pivot t) = Real.log ((t:ℝ)+1) := by
  simpa only [Scalar.X_zero,Scalar.H_zero,Nat.cast_add_one,pivot] using
    h (t+1) (Nat.succ_pos t) 0 ⟨le_rfl,zero_le_one⟩

theorem tangent_left (H : ℝ → ℝ) (hq : q < pivot t) :
    tangent t H q = Real.log ((t:ℝ)+1) - ((t:ℝ)+1)/2 * (q-pivot t) := ite_eq_left hq

theorem tangent_right (H : ℝ → ℝ) (hq : pivot t ≤ q) :
    tangent t H q = H q := ite_eq_right hq.not_gt

theorem tangent_pivot (H : ℝ → ℝ) (t : ℕ) : tangent t H (pivot t) = H (pivot t) :=
  tangent_right H le_rfl

/-- Jensen's estimate for a finite realizing distribution; zero entries
are handled separately to keep the logarithm argument positive. -/
theorem neg_log_le_profile (h : Scalar.Profile H) (hq : q ∈ Set.Ioc (0:ℝ) 1) :
    -Real.log q ≤ H q := by
  obtain ⟨n,w,hw,hs,hc,he⟩ := h.attained hq
  have hterm (i : Fin n) : w i * Real.log (w i) ≤
      w i * Real.log q + ((w i)^2*q⁻¹ - w i) := by
    rcases (hw i).eq_or_lt with heq|hp
    · simp [← heq]
    have hl := Real.log_le_sub_one_of_pos (div_pos hp hq.1)
    rw [Real.log_div hp.ne' hq.1.ne'] at hl
    calc
      _ = w i * Real.log q + w i * (Real.log (w i)-Real.log q) := by ring
      _ ≤ w i * Real.log q + w i * (w i/q-1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hp.le)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hh := Finset.sum_le_sum (s := univ) (fun i _ ↦ hterm i)
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,hs,hc,
    mul_inv_cancel₀ hq.1.ne',one_mul,sub_self,add_zero] at hh
  exact (neg_le_neg hh).trans_eq he

theorem tangent_le_profile (h : Scalar.Profile H) (t : ℕ) (hq : q ∈ Set.Ioc (0:ℝ) 1) :
    tangent t H q ≤ H q := by
  rcases lt_or_ge q (pivot t) with hlt|hle
  · have hk : 0 < (t:ℝ)+1 := by positivity
    have hh := Real.log_le_sub_one_of_pos (mul_pos hk hq.1)
    rw [Real.log_mul hk.ne' hq.1.ne'] at hh
    rw [tangent,ite_eq_left hlt]
    refine le_trans ?_ (neg_log_le_profile h hq)
    linarith only [hh,mul_pivot t,mul_lt_mul_of_pos_left hlt hk]
  · exact (tangent_right H hle).le

theorem tangent_anti (h : Scalar.Profile H) (t : ℕ) :
    AntitoneOn (tangent t H) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  have hk : 0 < ((t:ℝ)+1)/2 := by positivity
  rcases lt_or_ge x (pivot t) with hxl|hxr
  · rw [tangent_left H hxl]
    rcases lt_or_ge y (pivot t) with hyl|hyr
    · rw [tangent_left H hyl]
      exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hxy le_rfl) hk.le)
    · rw [tangent_right H hyr,← profile_pivot h t]
      refine (h.anti ⟨pivot_pos t,pivot_le_one t⟩ hy hyr).trans ?_
      linarith only [mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hxl.le)]
  · rw [tangent_right H hxr,tangent_right H (hxr.trans hxy)]
    exact h.anti hx hy hxy

theorem uniform_law (h : Scalar.Profile H) (I : Type) [Fintype I]
    (hI : Fintype.card I = t+1) :
    (∑ _i : I, pivot t) = 1 ∧ (∑ _i : I, (pivot t)^2) = pivot t ∧
      -(∑ _i : I, pivot t * Real.log (pivot t)) = H (pivot t) := by
  have hh : Real.log (pivot t) = -Real.log ((t:ℝ)+1) := by
    rw [pivot,one_div,Real.log_inv]
  simp only [sum_const,card_univ,nsmul_eq_mul,hI,Nat.cast_add_one]
  refine ⟨mul_pivot t,?_,?_⟩
  · rw [sq,← mul_assoc,mul_pivot,one_mul]
  · rw [← mul_assoc,mul_pivot,one_mul,hh,neg_neg,profile_pivot h t]

theorem reciprocal_factor (h : Scalar.Profile H) (t : ℕ) (z : ℝ) :
    deletionFactor (tangent t H) (-((t:ℝ)+1)/2) (pivot t) z = multiplier t z := by
  rw [deletionFactor,tangent_pivot,profile_pivot h t]
  have he : -Real.log ((t:ℝ)+1) - 2*(-((t:ℝ)+1)/2)*(z-pivot t) =
      -Real.log ((t:ℝ)+1) + (((t:ℝ)+1)*z-1) := by linarith only [mul_pivot t]
  rw [he,Real.exp_add,Real.exp_neg,Real.exp_log (by positivity),multiplier,pivot,one_div]

theorem multiplier_pivot (t : ℕ) : multiplier t (pivot t) = pivot t := by
  rw [multiplier,mul_pivot,sub_self,Real.exp_zero,mul_one]

theorem lt_multiplier (t : ℕ) (hne : z ≠ pivot t) : z < multiplier t z := by
  have h : ((t:ℝ)+1)*z - 1 ≠ 0 := by
    intro he
    apply hne
    exact mul_left_cancel₀ (by positivity : (t:ℝ)+1 ≠ 0)
      ((sub_eq_zero.mp he).trans (mul_pivot t).symm)
  have he : z = pivot t * (((t:ℝ)+1)*z - 1 + 1) := by
    rw [sub_add_cancel,← mul_assoc,mul_comm (pivot t),mul_pivot,one_mul]
  exact he.trans_lt (mul_lt_mul_of_pos_left (Real.add_one_lt_exp h) (pivot_pos t))

/-- The deletion sandwich forces exactly one negligible-neighbor class,
and the limiting closed nondegree is exactly its mass. -/
theorem deletion_rigidity {I : Type} (t : ℕ) (J : Finset I)
    (low : multiplier t z ≤ ∑ _i ∈ J, pivot t)
    (high : (∑ _i ∈ J, pivot t) ≤ z) :
    ∃ i, J = {i} ∧ z = pivot t := by
  have hz : z = pivot t := by
    by_contra hn
    exact (lt_multiplier t hn).not_ge (low.trans high)
  subst z
  rw [multiplier_pivot] at low
  have he := high.antisymm low
  rw [sum_const,nsmul_eq_mul] at he
  have hc : (J.card:ℝ) = 1 := mul_right_cancel₀ (pivot_pos t).ne' (by rw [he,one_mul])
  obtain ⟨i,hi⟩ := card_eq_one.mp (show J.card = 1 by exact_mod_cast hc)
  exact ⟨i,hi,rfl⟩

#print axioms tangent_le_profile
#print axioms tangent_anti
#print axioms uniform_law
#print axioms reciprocal_factor
#print axioms deletion_rigidity
end
end KiwiLean.P6b.Reciprocal
