import KiwiLean.R411.KarlinReduction

/-! # Replacing an initial segment by a polynomial jet

Continue the top derivative to the left of b by a line, then integrate
with the original constants at b. The construction preserves every jet
on the entire right half-line, including the junction.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set MeasureTheory intervalIntegral

def splice : ℕ → ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0, b, a, F, x => F (max b x) + a * max (b-x) 0
  | m+1, b, a, F, x => F b + ∫ y in b..x, splice m b a (deriv F) y

variable {m k : ℕ} {a b x : ℝ} {F : ℝ → ℝ}

theorem smooth_succ : ContDiff ℝ (↑(m+1 : ℕ)) F ↔
    Differentiable ℝ F ∧ ContDiff ℝ m (deriv F) := by
  rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv]
  simp

theorem smooth_splice (hf : ContDiff ℝ m F) (b a : ℝ) :
    ContDiff ℝ m (splice m b a F) := by
  induction m generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (hf.continuous.comp (continuous_const.max continuous_id)).add
      (continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const))
  | succ m ih =>
    obtain ⟨_,hg⟩ := smooth_succ.mp hf
    have hh := ih hg
    have hc := hh.continuous
    have hd (x : ℝ) : HasDerivAt (splice (m+1) b a F) (splice m b a (deriv F) x) x :=
      (integral_hasDerivAt_right (hc.intervalIntegrable b x)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (F b)
    rw [smooth_succ,show deriv (splice (m+1) b a F) = splice m b a (deriv F) from
      funext fun x => (hd x).deriv]
    exact ⟨fun x => (hd x).differentiableAt,hh⟩

theorem splice_deriv (hf : ContDiff ℝ (↑(m+1 : ℕ)) F) (b a : ℝ) :
    deriv (splice (m+1) b a F) = splice m b a (deriv F) := by
  have hc := (smooth_splice (smooth_succ.mp hf).2 b a).continuous
  funext x
  exact ((integral_hasDerivAt_right (hc.intervalIntegrable b x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (F b)).deriv

theorem splice_jet (hf : ContDiff ℝ m F) (hk : k ≤ m) (b a : ℝ) :
    iteratedDeriv k (splice m b a F) = splice (m-k) b a (iteratedDeriv k F) := by
  induction k generalizing m F with
  | zero => simp
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [iteratedDeriv_succ',splice_deriv hf,ih (smooth_succ.mp hf).2 (by omega),
        iteratedDeriv_succ',Nat.succ_sub_succ_eq_sub]

theorem splice_right (hf : ContDiff ℝ m F) (hx : b ≤ x) (a : ℝ) :
    splice m b a F x = F x := by
  induction m generalizing F x with
  | zero => simp [splice,max_eq_right hx,max_eq_right (sub_nonpos.mpr hx)]
  | succ m ih =>
    obtain ⟨hd,hg⟩ := smooth_succ.mp hf
    have he : ∫ t in b..x, splice m b a (deriv F) t = ∫ t in b..x, deriv F t := by
      apply integral_congr
      rw [uIcc_of_le hx]
      exact fun _ ht => ih hg ht.1
    rw [splice,he,integral_eq_sub_of_hasDerivAt (fun t _ => (hd t).hasDerivAt)
      (hg.continuous.intervalIntegrable b x)]
    ring

theorem splice_top (hf : ContDiff ℝ m F) (b a x : ℝ) :
    iteratedDeriv m (splice m b a F) x = iteratedDeriv m F (max b x) + a * max (b-x) 0 := by
  rw [splice_jet hf le_rfl,Nat.sub_self,splice]

theorem splice_lip {L σ : ℝ} (hf : ContDiff ℝ m F) (hb : b ∈ Icc 0 L) (ha : |a| ≤ σ)
    (hl : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
      |iteratedDeriv m F x - iteratedDeriv m F y| ≤ σ * |x-y|)
    (x : ℝ) (hx : x ∈ Icc 0 L) (y : ℝ) (hy : y ∈ Icc 0 L) :
    |iteratedDeriv m (splice m b a F) x - iteratedDeriv m (splice m b a F) y| ≤ σ * |x-y| := by
  have he (x y : ℝ) : |max b x - max b y| + |max (b-x) 0 - max (b-y) 0| = |x-y| := by
    rcases le_total x b with h|h <;> rcases le_total y b with h'|h'
    · rw [max_eq_left h,max_eq_left h',max_eq_left (sub_nonneg.mpr h),
        max_eq_left (sub_nonneg.mpr h'),sub_self,abs_zero,zero_add]
      rw [show b-x-(b-y) = y-x by ring,abs_sub_comm]
    · rw [max_eq_left h,max_eq_right h',max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h'),sub_zero,abs_of_nonpos (sub_nonpos.mpr h'),
        abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr (h.trans h'))]
      ring
    · rw [max_eq_right h,max_eq_left h',max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h'),zero_sub,abs_neg,abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h'),abs_of_nonneg (sub_nonneg.mpr (h'.trans h))]
      ring
    · rw [max_eq_right h,max_eq_right h',max_eq_right (sub_nonpos.mpr h),
        max_eq_right (sub_nonpos.mpr h'),sub_self,abs_zero,add_zero]
  have hm (x : ℝ) (hx : x ∈ Icc 0 L) : max b x ∈ Icc 0 L :=
    ⟨hb.1.trans (le_max_left _ _),max_le hb.2 hx.2⟩
  rw [splice_top hf,splice_top hf,add_sub_add_comm,←mul_sub,←he,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hl _ (hm x hx) _ (hm y hy))
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)))

#print axioms splice_lip
#print axioms splice_right
end KiwiLean.R411.Collar
