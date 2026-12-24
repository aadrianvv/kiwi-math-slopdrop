import KiwiLean.R404.TriangularArmFromEnvelope
import KiwiLean.R404.TriangularPivotalUpper

/-!
# Closing the single-source bound by induction on the radius

The Russo estimate at u uses one-arm tests controlled by the
point estimate through u/2 only. The finite induction is uniform
over the interval of probabilities between p and 1/2. If the total
parameter cost on scale r is small enough, Russo adds at most one
to the critical upper bound. No near-critical circuit, point-arm or
annular one-arm estimate is assumed.
-/

namespace KiwiLean.R404.Triangular.Pivotal

open KiwiLean.R398.Arm MeasureTheory Set Real
noncomputable section

abbrev paramSpan (p : Icc (0:ℝ) 1) :=
  Ioo (min (critical:ℝ) (p:ℝ)) (max (critical:ℝ) (p:ℝ))

abbrev closedSpan (p : Icc (0:ℝ) 1) :=
  Icc (min (critical:ℝ) (p:ℝ)) (max (critical:ℝ) (p:ℝ))

variable {p q : Icc (0:ℝ) 1} {r M D K : ℝ}

theorem closer (hq : (q:ℝ) ∈ closedSpan p) :
    |(q:ℝ)-(critical:ℝ)| ≤ |(p:ℝ)-(critical:ℝ)| := by
  rcases le_total (critical:ℝ) (p:ℝ) with h|h
  · rw [closedSpan,min_eq_left h,max_eq_right h] at hq
    rw [abs_of_nonneg (sub_nonneg.mpr hq.1),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hq.2]
  rw [closedSpan,min_eq_right h,max_eq_left h] at hq
  rw [abs_of_nonpos (sub_nonpos.mpr hq.2),abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [hq.1]

theorem span_subset (hq : (q:ℝ) ∈ closedSpan p) : paramSpan q ⊆ paramSpan p :=
  Ioo_subset_Ioo (le_min (min_le_left _ _) hq.1) (max_le (le_max_left _ _) hq.2)

theorem moderate (hp : |(p:ℝ)-(critical:ℝ)| ≤ 1/4) (hq : (q:ℝ) ∈ closedSpan p) :
    1/4 ≤ (q:ℝ) ∧ (q:ℝ) ≤ 3/4 := by
  have small := abs_le.mp ((closer hq).trans hp)
  have e : (critical:ℝ) = 1/2 := rfl
  constructor <;> linarith only [e,small.1,small.2]

theorem CriticalEnvelope.point_bootstrap (env : CriticalEnvelope M D) (hk : 1 ≤ K)
    (hp : |(p:ℝ)-(critical:ℝ)| ≤ 1/4)
    (budget : |(p:ℝ)-(critical:ℝ)| *
      (pivotalSumConstant (completeCoeff M D K)*r^(3/4:ℝ)) ≤ 1)
    (multi : ∀ q : Icc (0:ℝ) 1, (q:ℝ) ∈ paramSpan p → MultiPower q r K) :
    ∀ x : ℝ, 0 < x → x ≤ r → ∀ q : Icc (0:ℝ) 1, (q:ℝ) ∈ closedSpan p →
      x^armExponent * euclideanArmProb q x ≤ M+1 := by
  let B := pivotalSumConstant (completeCoeff M D K)
  have nn : 0 ≤ B := pivotalSumConstant_nonneg
    ((zero_le_one.trans hk).trans (completeCoeff_ge _ _ _))
  have trivial (x : ℝ) (xp : 0 < x) (small : x ≤ 65536) (q : Icc (0:ℝ) 1) :
      x^armExponent * euclideanArmProb q x ≤ M+1 :=
    (mul_le_of_le_one_right (Real.rpow_nonneg xp.le _)
      (show euclideanArmProb q x ≤ 1 from measureReal_le_one)).trans
        ((Real.rpow_le_rpow xp.le small (by norm_num [armExponent])).trans
          (env.big.trans (by linarith)))
  have steps (n : ℕ) : ∀ x : ℝ, 0 < x → x ≤ r → x ≤ (2:ℝ)^n →
      ∀ q : Icc (0:ℝ) 1, (q:ℝ) ∈ closedSpan p →
      x^armExponent * euclideanArmProb q x ≤ M+1 := by
    induction n with
    | zero =>
      intro x xp _ small q _
      exact trivial x xp (by norm_num at small;linarith) q
    | succ n ih =>
      intro x xp xr small q hq
      by_cases sm : x ≤ 65536
      · exact trivial x xp sm q
      have growth : |euclideanArmProb q x - euclideanArmProb critical x| ≤
          |(q:ℝ)-(critical:ℝ)| * (B*x^(3/4-armExponent)) := by
        apply euclideanArm_pivotal_bound_abs xp critical q
        intro u hu
        have hu' := span_subset hq hu
        have huu : (u:ℝ) ∈ closedSpan p := ⟨hu'.1.le,hu'.2.le⟩
        obtain ⟨lo,hi⟩ := moderate hp huu
        have half : halfArm u x M := by
          intro y yp yx
          rw [pow_succ] at small
          exact ih y yp (by linarith only [yp,yx,xr]) (by linarith only [yx,small]) u huu
        exact (env.armPower hk lo hi ((multi u hu').mono xr) half).pivotal_sum (not_le.mp sm).le
      have pay : (euclideanArmProb q x - euclideanArmProb critical x) * x^armExponent ≤ 1 := by
        calc
          _ ≤ |(q:ℝ)-(critical:ℝ)| * (B*x^(3/4-armExponent)) * x^armExponent :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans growth) (Real.rpow_nonneg xp.le _)
          _ = |(q:ℝ)-(critical:ℝ)| * (B*x^(3/4:ℝ)) := by
            rw [mul_assoc,mul_assoc,← Real.rpow_add xp,sub_add_cancel]
          _ ≤ |(p:ℝ)-(critical:ℝ)| * (B*r^(3/4:ℝ)) :=
            mul_le_mul (closer hq) (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow xp.le xr (by norm_num)) nn)
              (mul_nonneg nn (Real.rpow_nonneg xp.le _)) (abs_nonneg _)
          _ ≤ 1 := budget
      linarith only [pay,env.prior x xp]
  intro x xp xr q hq
  obtain ⟨n,_,h⟩ := exists_nat_pow_near (le_max_left (1:ℝ) x) (by norm_num : (1:ℝ) < 2)
  exact steps (n+1) x xp xr ((le_max_right _ _).trans h.le) q hq

theorem CriticalEnvelope.bootstrap (env : CriticalEnvelope M D) (hk : 1 ≤ K)
    (hp : |(p:ℝ)-(critical:ℝ)| ≤ 1/4)
    (budget : |(p:ℝ)-(critical:ℝ)| *
      (pivotalSumConstant (completeCoeff M D K)*r^(3/4:ℝ)) ≤ 1)
    (multi : ∀ q : Icc (0:ℝ) 1, (q:ℝ) ∈ paramSpan p → MultiPower q r K)
    (q : Icc (0:ℝ) 1) (hq : (q:ℝ) ∈ paramSpan p) :
    ArmPower q r (completeCoeff M D K) := by
  have hs : (q:ℝ) ∈ closedSpan p := ⟨hq.1.le,hq.2.le⟩
  obtain ⟨lo,hi⟩ := moderate hp hs
  refine env.armPower hk lo hi (multi q hq) ?_
  intro x xp small
  exact env.point_bootstrap hk hp budget multi x xp (by linarith) q hs

end
end KiwiLean.R404.Triangular.Pivotal
