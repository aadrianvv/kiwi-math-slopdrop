import KiwiLean.R411.DualContacts

/-! # The truncated-power dual kernel

Polynomial tests give a constant value to the left of the interval and
a uniform strictly positive lower bound through the frozen segment.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Spline

def truncated (L : ℝ) (m : ℕ) (t : ℝ) : Values L :=
  ⟨fun x => (max ((x:ℝ)-t) 0)^m,
    ((continuous_subtype_val.sub continuous_const).max continuous_const).pow _⟩

def entire (L : ℝ) (m : ℕ) (t : ℝ) : Values L :=
  ⟨fun x => ((x:ℝ)-t)^m,(continuous_subtype_val.sub continuous_const).pow _⟩

def kernel (n : ℕ) {L : ℝ} (μ : StrongDual ℝ (Values L)) (t : ℝ) :=
  μ (truncated L (n-1) t)

variable {n : ℕ} {L b E u t : ℝ} {μ : StrongDual ℝ (Values L)} {F : ℝ → ℝ}

theorem truncated_continuous (L : ℝ) (m : ℕ) : Continuous (truncated L m) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × Segment L => (max ((p.2:ℝ) - p.1) 0)^m)
  fun_prop

theorem kernel_continuous (μ : StrongDual ℝ (Values L)) (n : ℕ) :
    Continuous (kernel n μ) := μ.continuous.comp (truncated_continuous L (n-1))

theorem kernel_right (hn : 2 ≤ n) (μ : StrongDual ℝ (Values L)) (ht : L ≤ t) :
    kernel n μ t = 0 := by
  have he : truncated L (n-1) t = 0 := by
    ext x
    change (max ((x:ℝ)-t) 0)^(n-1) = 0
    rw [max_eq_right (sub_nonpos.mpr (x.property.2.trans ht)),zero_pow (by omega)]
  rw [kernel,he,map_zero]

theorem power_top (m : ℕ) (x t : ℝ) :
    iteratedDeriv m (fun y => (y-t)^m) x = m.factorial := by
  simp only [sub_eq_add_neg]
  rw [iteratedDeriv_comp_add_const m (fun u => u^m)]
  simp [iteratedDeriv_pow,Nat.descFactorial_self]

theorem Support.moment (h : Support n L b (Objective n F) μ u) (hf : Frozen n L b F)
    (t s : ℝ) : μ (entire L (n-1) t) = μ (entire L (n-1) s) := by
  apply le_antisymm <;> suffices hh : ∀ t s : ℝ,
      μ (entire L (n-1) t) ≤ μ (entire L (n-1) s) from hh _ _
  all_goals
    intro v w
    have hc (z : ℝ) : ContDiff ℝ (n-1:ℕ) (fun y => (y-z)^(n-1)) := by fun_prop
    let P := (fun y => (y-w)^(n-1)) - (fun y => (y-v)^(n-1))
    have hu (x : ℝ) : iteratedDeriv (n-1) P x = 0 := by
      unfold P
      rw [iteratedDeriv_sub (hc w).contDiffAt (hc v).contDiffAt,
        power_top,power_top,sub_self]
    have hd : ContDiff ℝ (n-1:ℕ) P := (hc w).sub (hc v)
    obtain ⟨hg,he⟩ := hf.regular.plus hd hu
    have hh := h.lower _ hg (by rw [he,add_zero])
    rw [show trace L (F+P) hg.smooth.continuous =
      trace L F hf.1.1.continuous + (entire L (n-1) w - entire L (n-1) v) from rfl,
      map_add,map_sub,h.active hf] at hh
    linarith

theorem kernel_left (h : Support n L b (Objective n F) μ u) (hf : Frozen n L b F)
    (ht : t ≤ 0) : kernel n μ t = μ (entire L (n-1) 0) := by
  have he : truncated L (n-1) t = entire L (n-1) t := by
    ext x
    change (max ((x:ℝ)-t) 0)^(n-1) = ((x:ℝ)-t)^(n-1)
    rw [max_eq_left (sub_nonneg.mpr (ht.trans x.property.1))]
  rw [kernel,he,h.moment hf t 0]

theorem radius_test (hn : 100 ≤ n) (hb : b ∈ Ioc (0:ℝ) (7/15)) :
    (n:ℝ)*(2*b)^(n-1) < 1 := by
  have hb' := hb.1
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show 2*b ≤ 14/15 by linarith [hb.2]) _) (by positivity)) ?_
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.cast_succ,Nat.succ_sub_one,show (14/15:ℝ)^n = (14/15)^(n-1)*(14/15) by
      rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    have h' : ((n:ℝ)+1)*(14/15) ≤ n := by linarith [show (100:ℝ) ≤ n by exact_mod_cast hn]
    linarith only [ih,mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (14/15:ℝ)^(n-1))]

theorem kernel_pos_of_radius (hn : 2 ≤ n)
    (hradius : (n:ℝ)*(2*b)^(n-1) < 1) (hL : 2 ≤ L) (hb : b ∈ Ioc (0:ℝ) (7/15))
    (h : Support n L b (Objective n F) μ u) (hf : Frozen n L b F)
    (ht : t ≤ b) : 0 < kernel n μ t := by
  let c := (n:ℝ)*2^(n-1)
  have hc : 0 < c := by unfold c; positivity
  let P (y : ℝ) := c*(y-t)^(n-1)
  have hp (x : ℝ) : iteratedDeriv (n-1) P x = sigma n := by
    unfold P
    rw [iteratedDeriv_const_mul_field,power_top]
    unfold sigma c
    conv => rhs; rw [show n.factorial = n*(n-1).factorial by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using Nat.factorial_succ (n-1)]
    push_cast
    ring
  have hg : Regular n L b P := by
    refine ⟨by unfold P; fun_prop,?_,fun x _ => by rw [hp,hp]⟩
    intro x _ y _
    rw [hp,hp,sub_self,abs_zero]
    unfold sigma
    positivity
  have hh := h.lower P hg (by unfold Objective; rw [hp]; exact objective_le (by omega) hL hf)
  rw [show trace L P hg.smooth.continuous = c • entire L (n-1) t from rfl,
    map_smul,smul_eq_mul] at hh
  have hd : b^(n-1)*u < μ (entire L (n-1) t) := by
    apply lt_of_mul_lt_mul_left _ hc.le
    rw [←mul_assoc,show c*b^(n-1) = (n:ℝ)*(2*b)^(n-1) by unfold c; rw [mul_pow,mul_assoc]]
    exact (mul_lt_of_lt_one_left h.pos hradius).trans_le hh
  have he := h.test_bound (entire L (n-1) t - truncated L (n-1) t)
    (pow_pos hb.1 (n-1)) (by
      intro x
      change |((x:ℝ)-t)^(n-1) - (max ((x:ℝ)-t) 0)^(n-1)| ≤ _
      rcases le_total (x:ℝ) t with hx|hx
      · rw [max_eq_right (sub_nonpos.mpr hx),zero_pow (by omega : n-1 ≠ 0),sub_zero,
          abs_pow,abs_of_nonpos (sub_nonpos.mpr hx)]
        exact pow_le_pow_left₀ (by linarith) (by linarith [x.property.1]) _
      rw [max_eq_left (sub_nonneg.mpr hx),sub_self,abs_zero]
      exact (pow_pos hb.1 _).le)
  rw [map_sub] at he
  unfold kernel
  linarith only [hd,he]

theorem kernel_pos (hn : 100 ≤ n) (hL : 2 ≤ L) (hb : b ∈ Ioc (0:ℝ) (7/15))
    (h : Support n L b (Objective n F) μ u) (hf : Frozen n L b F)
    (ht : t ≤ b) : 0 < kernel n μ t :=
  kernel_pos_of_radius (by omega) (radius_test hn hb) hL hb h hf ht

#print axioms kernel_pos
#print axioms kernel_left
end KiwiLean.R411.Collar
