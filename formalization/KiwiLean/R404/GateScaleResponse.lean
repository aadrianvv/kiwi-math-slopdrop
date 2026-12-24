import KiwiLean.R404.GateGuard
import KiwiLean.R404.GateCriticalTransfer

/-! A square derivative bound at each small physical scale inside the
board suffices. Choose the largest admissible subscale at the actual
bias, then use the logarithmic Russo estimate on the board itself. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm RectPivotal
open scoped Classical

def ScaleResponse (ε : ℝ) : Prop :=
  ∃ (L : ℕ) (a b : ℝ), 1 ≤ L ∧ 0 < a ∧ 0 < b ∧ ∀ᶠ t : ℕ in atTop,
    ∀ r : ℕ, L*t ≤ r → ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 → NoEarlier ε p (4*r+1) →
    (1/2-(p:ℝ))*(t:ℝ)^(3/4:ℝ) ≤ b → a*(t:ℝ)^(3/4:ℝ) ≤ squareCost p (4*r)

theorem square_of_response {ε : ℝ} (ep : 0 < ε) (response : ScaleResponse ε) :
    ReciprocalSquare ε := by
  obtain ⟨L,a,b,lp,ap,bp,law⟩ := response
  obtain ⟨T,fromT⟩ := eventually_atTop.mp (law.and (eventually_gt_atTop 0))
  have Tp := (fromT T le_rfl).2
  have power := Real.rpow_pos_of_pos (Nat.cast_pos.mpr Tp : 0 < (T:ℝ)) (3/4:ℝ)
  let D := (2:ℝ)^(3/4:ℝ)
  let H := (2*(L:ℝ))^(3/4:ℝ)
  have Dp : 0 < D := by unfold D; positivity
  have Hp : 0 < H := by unfold H; positivity
  refine ⟨min (a/H) (a*b/D),lt_min (by positivity) (by positivity),?_⟩
  filter_upwards [eventually_ge_atTop (T*L),late_guard_near ep (div_pos bp power)]
    with r rt near p _ pc good
  let s := r/L
  have ts : T ≤ s := (Nat.le_div_iff_mul_le lp).mpr rt
  have sp := Tp.trans_le ts
  have sr : L*s ≤ r := Nat.mul_div_le _ _
  let δ := 1/2-(p:ℝ)
  let X := (r:ℝ)^(3/4:ℝ)
  let Y := squareCost p (4*r)
  have dp : 0 < δ := sub_pos.mpr pc
  have xn : 0 ≤ X := by unfold X; positivity
  have yn : 0 ≤ Y := by
    unfold Y
    rw [squareCost_eq]
    exact Finset.sum_nonneg fun _ _ => measureReal_nonneg
  let : Fintype (axisRectangle 0 0 (4*r) (4*r)) := (axisRectangle_finite 0 0 (4*r) (4*r)).fintype
  change min (a/H) (a*b/D) * X ≤ (1+δ*X) * ∑ i : axisRectangle 0 0 (4*r) (4*r), rectPivotalProbability p (4*r) (4*r) i.val
  rw [← squareCost_eq]
  change min _ _ * X ≤ (1+δ*X)*Y
  by_cases small : δ*(s:ℝ)^(3/4:ℝ) ≤ b
  · have bound : r ≤ 2*L*s := by
      have := Nat.mod_add_div r L
      have := Nat.mod_lt r lp
      have := Nat.le_mul_of_pos_right L sp
      rw [mul_assoc]
      dsimp [s] at *
      omega
    have grow : X ≤ H*(s:ℝ)^(3/4:ℝ) := by
      unfold H
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast bound) (by norm_num)
    have cost := (fromT s ts).1 r sr p pc good small
    calc
      _ ≤ a/H * (H*(s:ℝ)^(3/4:ℝ)) :=
        mul_le_mul (min_le_left _ _) grow xn (div_pos ap Hp).le
      _ = a*(s:ℝ)^(3/4:ℝ) := by rw [← mul_assoc,div_mul_cancel₀ _ Hp.ne']
      _ ≤ Y := cost
      _ ≤ _ := le_mul_of_one_le_left yn (le_add_of_nonneg_right (by positivity))
  obtain ⟨t,tt,st,inside,wide⟩ := last_small_scale Tp dp
    ((le_div_iff₀ power).mp (near p pc good).le) (lt_of_not_ge small)
  have cost := (fromT t tt).1 r ((Nat.mul_le_mul_left L st).trans sr) p pc good inside
  have bound : a*b/D ≤ δ*Y := by
    apply (div_le_iff₀ Dp).mpr
    calc
      _ ≤ a*(D*(δ*(t:ℝ)^(3/4:ℝ))) := mul_le_mul_of_nonneg_left wide ap.le
      _ = δ*(a*(t:ℝ)^(3/4:ℝ))*D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost dp.le) Dp.le
  calc
    _ ≤ δ*Y*X := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans bound) xn
    _ = δ*X*Y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) yn

#print axioms square_of_response
end KiwiLean.R404.Triangular.Nolin.Gates
