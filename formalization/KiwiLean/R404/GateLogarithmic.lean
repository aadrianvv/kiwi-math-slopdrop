import KiwiLean.R404.NormalizedGate
import KiwiLean.R404.LogarithmicRusso

/-! A borderline lower estimate for the centred gates suffices. Allow
their normalized occurrence probability to decay as the reciprocal of
one plus the physical bias. Passing to logarithmic bias in Russo's
formula recovers a uniform bound before the first square failure. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm RectPivotal

def ReciprocalGate (ε : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ r : ℕ in atTop, ∀ p : Icc (0:ℝ) 1, 0 < (p:ℝ) → (p:ℝ) < 1/2 →
    NoEarlier ε p (4*r+1) →
    a ≤ (siteLaw p).real (cross r (4*r) (4*r)) * (r:ℝ)^(5/4:ℝ) *
      (1 + (1/2-(p:ℝ)) * (r:ℝ)^(3/4:ℝ))

def ReciprocalSquare (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ s : ℕ in atTop, ∀ p : Icc (0:ℝ) 1, 0 < (p:ℝ) → (p:ℝ) < 1/2 →
      NoEarlier ε p (4*s+1) →
      let : Fintype (axisRectangle 0 0 (4*s) (4*s)) := (axisRectangle_finite 0 0 (4*s) (4*s)).fintype
      c * (s:ℝ)^(3/4:ℝ) ≤ (1 + (1/2-(p:ℝ)) * (s:ℝ)^(3/4:ℝ)) *
        ∑ i : axisRectangle 0 0 (4*s) (4*s), rectPivotalProbability p (4*s) (4*s) i.val

private theorem sum_bound {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2) (low : ReciprocalGate ε) :
    ReciprocalSquare ε := by
  obtain ⟨a,ap,law⟩ := low
  obtain ⟨R,ready⟩ := eventually_atTop.mp law
  obtain ⟨b,bp,extend⟩ := landed_from_one_cross ep eh
  refine ⟨a*b,mul_pos ap bp,?_⟩
  filter_upwards [eventually_ge_atTop (8*R+32)] with s big p pp pc guard
  let r := s/8
  let δ := 1/2-(p:ℝ)
  let m := (siteLaw p).real (cross r (4*r) (4*r))
  have mn : 0 ≤ m := measureReal_nonneg
  have dp : 0 < δ := sub_pos.mpr pc
  have rp : 0 < r := by dsimp [r]; omega
  have rs : r ≤ s := by dsimp [r]; omega
  have sp : 0 < (s:ℝ) := by exact_mod_cast rp.trans_le rs
  have minor : minority p = p := min_eq_left (show (p:ℝ) ≤ 1 - (p:ℝ) by linarith)
  have square : ε ≤ (siteLaw p).real (horizontalRect 0 0 (2*r) (2*r)) := by
    by_contra! h
    exact guard (2*r) (by omega) ⟨by omega,by rw [minor]; exact h.le⟩
  have price := extend p pc.le r s rp rs (by dsimp [r]; omega) square
  have pay := centralBoard_sum_lower p
    (fun x hx => (price x hx).trans (landed_probability_le_pivotal p (by omega : 0 < 4*s) x))
  have gate := ready r (by dsimp [r]; omega) p pp pc (guard.shrink le_rfl (by omega))
  have scale : a ≤ m * (s:ℝ)^(5/4:ℝ) * (1 + δ*(s:ℝ)^(3/4:ℝ)) := by
    apply gate.trans
    have grow {u : ℝ} (hu : 0 ≤ u) := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) r)
      (Nat.cast_le.mpr rs) hu
    exact mul_le_mul (mul_le_mul_of_nonneg_left (grow (by norm_num)) mn)
      (by gcongr) (by change 0 ≤ 1+δ*(r:ℝ)^(3/4:ℝ); positivity)
      (by positivity)
  have identity : (s:ℝ)^(5/4:ℝ) * (s:ℝ)^(3/4:ℝ) = (s:ℝ)^2 := by
    rw [← Real.rpow_add sp]
    norm_num
  calc
    _ ≤ m * (s:ℝ)^(5/4:ℝ) * (1+δ*(s:ℝ)^(3/4:ℝ)) * b * (s:ℝ)^(3/4:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right scale bp.le) (by positivity)
    _ = (1+δ*(s:ℝ)^(3/4:ℝ)) * ((s:ℝ)^2*(m*b)) := by rw [← identity]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left pay (by positivity)

theorem guard_of_square {ε : ℝ} (low : ReciprocalSquare ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 →
      NoEarlier ε p (4*s+1) → (1/2-(p:ℝ)) * (s:ℝ)^(3/4:ℝ) ≤ C := by
  obtain ⟨c,cp,sum⟩ := low
  refine ⟨Real.exp (1/c),Real.exp_pos _,?_⟩
  filter_upwards [sum,eventually_gt_atTop 0] with s h sp p pc guard
  let A := (s:ℝ)^(3/4:ℝ)
  have Ap : 0 < A := Real.rpow_pos_of_pos (Nat.cast_pos.mpr sp) _
  let Y := 1 + (1/2-(p:ℝ))*A
  have Y1 : 1 ≤ Y := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr pc.le) Ap.le)
  let : Fintype (axisRectangle 0 0 (4*s) (4*s)) := (axisRectangle_finite 0 0 (4*s) (4*s)).fintype
  obtain ⟨q,hq,eq⟩ := rect_log_russo (4*s) (4*s) (u:=p) (v:=critical) pc Ap
  have close : |(q:ℝ)-(critical:ℝ)| ≤ |(p:ℝ)-(critical:ℝ)| := by
    rw [abs_of_neg (sub_neg.mpr hq.2),abs_of_neg (sub_neg.mpr (show (p:ℝ)<(critical:ℝ) from pc))]
    linarith only [hq.1]
  have at_q := h q (p.2.1.trans_lt hq.1) hq.2 (guard.shrink close le_rfl)
  have bound : Real.log Y * (c*A) ≤ 1 * A := by
    apply (mul_le_mul_of_nonneg_left at_q (Real.log_nonneg Y1)).trans
    apply eq.le.trans
    exact mul_le_mul_of_nonneg_right ((sub_le_self _ measureReal_nonneg).trans measureReal_le_one) Ap.le
  rw [← mul_assoc] at bound
  have cap := (Real.log_le_iff_le_exp (one_pos.trans_le Y1)).mp
    ((le_div_iff₀ cp).mpr (le_of_mul_le_mul_right bound Ap))
  exact (le_add_of_nonneg_left zero_le_one).trans cap

theorem subcritical_guard_bound {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2) (low : ReciprocalGate ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 →
      NoEarlier ε p (4*s+1) → (1/2-(p:ℝ)) * (s:ℝ)^(3/4:ℝ) ≤ C := by
  exact guard_of_square (sum_bound ep eh low)

theorem lower_of_reciprocal {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2)
    (low : ReciprocalGate ε) : GateLower ε := by
  obtain ⟨C,Cp,bound⟩ := subcritical_guard_bound ep eh low
  obtain ⟨a,ap,law⟩ := low
  refine ⟨a/(1+C),by positivity,?_⟩
  filter_upwards [bound,law] with r B H p pp pc good
  apply (div_le_iff₀ (by positivity : 0 < 1+C)).mpr
  exact (H p pp pc good).trans (mul_le_mul_of_nonneg_left
    (by gcongr; exact B p pc good) (mul_nonneg measureReal_nonneg (by positivity)))

#print axioms subcritical_guard_bound
#print axioms lower_of_reciprocal
end KiwiLean.R404.Triangular.Nolin.Gates
