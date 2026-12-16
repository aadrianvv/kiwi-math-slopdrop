import KiwiLean.R404.TriangularFourPower

/-!
# Simultaneous one-arm induction on the reflected interval

The input four-arm box test is required only strictly between the
critical and destination parameters. Reflection supplies the other
interval. At each positive scale we first bound all three-arm tests
by smaller point estimates, then run Russo with the enlarged fixed
coefficient. The parameter budget is chosen for that coefficient,
not for the original four-arm constant.
-/

namespace KiwiLean.R404.Triangular.Pivotal

open KiwiLean.R398.Arm MeasureTheory Set Real
noncomputable section

variable {p q u : Icc (0:ℝ) 1} {r K M D : ℝ}

theorem reflected_radius (p : Icc (0:ℝ) 1) :
    |(unitInterval.symm p:ℝ)-(critical:ℝ)| = |(p:ℝ)-(critical:ℝ)| := by
  rw [show (unitInterval.symm p:ℝ)-(critical:ℝ) = (critical:ℝ)-(p:ℝ) by
    change 1-(p:ℝ)-1/2 = 1/2-(p:ℝ)
    ring,abs_sub_comm]

theorem symmetric_span (h : |(q:ℝ)-(critical:ℝ)| ≤ |(p:ℝ)-(critical:ℝ)|)
    (hu : (u:ℝ) ∈ paramSpan q) :
    (u:ℝ) ∈ paramSpan p ∨ (unitInterval.symm u:ℝ) ∈ paramSpan p := by
  have hc : (critical:ℝ) = 1/2 := rfl
  change (u:ℝ) ∈ paramSpan p ∨ 1-(u:ℝ) ∈ paramSpan p
  rcases le_total (critical:ℝ) (p:ℝ) with cp|pc
  · rw [abs_of_nonneg (sub_nonneg.mpr cp)] at h
    rw [paramSpan,min_eq_left cp,max_eq_right cp]
    rcases le_total (critical:ℝ) (q:ℝ) with cq|qc
    · rw [abs_of_nonneg (sub_nonneg.mpr cq)] at h
      rw [paramSpan,min_eq_left cq,max_eq_right cq] at hu
      exact Or.inl ⟨hu.1,by linarith only [hu.2,h]⟩
    rw [abs_of_nonpos (sub_nonpos.mpr qc)] at h
    rw [paramSpan,min_eq_right qc,max_eq_left qc] at hu
    exact Or.inr ⟨by linarith only [hu.2,hc],by linarith only [hu.1,hc,h]⟩
  rw [abs_of_nonpos (sub_nonpos.mpr pc)] at h
  rw [paramSpan,min_eq_right pc,max_eq_left pc]
  rcases le_total (critical:ℝ) (q:ℝ) with cq|qc
  · rw [abs_of_nonneg (sub_nonneg.mpr cq)] at h
    rw [paramSpan,min_eq_left cq,max_eq_right cq] at hu
    exact Or.inr ⟨by linarith only [hu.2,hc,h],by linarith only [hu.1,hc]⟩
  rw [abs_of_nonpos (sub_nonpos.mpr qc)] at h
  rw [paramSpan,min_eq_right qc,max_eq_left qc] at hu
  exact Or.inl ⟨by linarith only [hu.1,h],hu.2⟩

structure FourReady (p : Icc (0:ℝ) 1) (r K M D : ℝ) : Prop where
  range : |(p:ℝ)-(critical:ℝ)| ≤ 1/4
  budget : |(p:ℝ)-(critical:ℝ)| *
    (pivotalSumConstant (completeCoeff M D (tripleCoeff M D K))*r^(3/4:ℝ)) ≤ 1
  four : ∀ q : Icc (0:ℝ) 1, (q:ℝ) ∈ paramSpan p → FourPower q r K

theorem FourReady.interior (h : FourReady p r K M D)
    (hq : |(q:ℝ)-(critical:ℝ)| ≤ |(p:ℝ)-(critical:ℝ)|)
    (hu : (u:ℝ) ∈ paramSpan q) :
    FourPower u r K ∧ |(u:ℝ)-(critical:ℝ)| ≤ |(p:ℝ)-(critical:ℝ)| := by
  refine ⟨?_,(closer (q := u) (p := q) ⟨hu.1.le,hu.2.le⟩).trans hq⟩
  rcases symmetric_span hq hu with good|other
  · exact h.four u good
  have reflected := (h.four _ other).flip
  rw [dual_dual] at reflected
  exact reflected

/-- The dyadic step uses the full function on x/2, but never the
unknown value at x. This includes the reflected parameter. -/
theorem FourReady.point (h : FourReady p r K M D) (env : CriticalEnvelope M D)
    (hk : 1 ≤ K) :
    ∀ x : ℝ, 0 < x → x ≤ r → ∀ q : Icc (0:ℝ) 1,
      |(q:ℝ)-(critical:ℝ)| ≤ |(p:ℝ)-(critical:ℝ)| →
      x^armExponent * euclideanArmProb q x ≤ M+1 := by
  let B := pivotalSumConstant (completeCoeff M D (tripleCoeff M D K))
  have hk' := hk.trans (tripleCoeff_ge hk M D)
  have nn : 0 ≤ B := pivotalSumConstant_nonneg
    ((zero_le_one.trans hk').trans (completeCoeff_ge _ _ _))
  have steps (n : ℕ) : ∀ x : ℝ, 0 < x → x ≤ r → x ≤ (2:ℝ)^n →
      ∀ q : Icc (0:ℝ) 1, |(q:ℝ)-(critical:ℝ)| ≤ |(p:ℝ)-(critical:ℝ)| →
        x^armExponent * euclideanArmProb q x ≤ M+1 := by
    induction n with
    | zero =>
      intro x xp _ small q _
      exact (mul_le_of_le_one_right (Real.rpow_nonneg xp.le _)
        (show euclideanArmProb q x ≤ 1 from measureReal_le_one)).trans
          ((Real.rpow_le_rpow xp.le (show x ≤ 65536 by norm_num at small;linarith)
            (by norm_num [armExponent])).trans (env.big.trans (by linarith)))
    | succ n ih =>
      intro x xp xr small q hq
      have half (u : Icc (0:ℝ) 1) (hu : |(u:ℝ)-(critical:ℝ)| ≤ |(p:ℝ)-(critical:ℝ)|) :
          halfArm u x M := by
        intro y yp yx
        rw [pow_succ] at small
        exact ih y yp (by linarith only [yp,yx,xr]) (by linarith only [yx,small]) u hu
      have inner : ∀ u : Icc (0:ℝ) 1, (u:ℝ) ∈ paramSpan q →
          MultiPower u x (tripleCoeff M D K) := by
        intro u hu
        obtain ⟨four,close⟩ := h.interior hq hu
        exact (four.mono xr).toMulti env hk (half u close)
          (half (unitInterval.symm u) (by rwa [reflected_radius]))
      have pay : |(q:ℝ)-(critical:ℝ)| * (B*x^(3/4:ℝ)) ≤ 1 :=
        (mul_le_mul hq (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow xp.le xr (by norm_num)) nn)
          (mul_nonneg nn (Real.rpow_nonneg xp.le _)) (abs_nonneg _)).trans h.budget
      exact env.point_bootstrap hk' (hq.trans h.range) pay inner x xp le_rfl q
        ⟨min_le_right _ _,le_max_right _ _⟩
  intro x xp xr q hq
  obtain ⟨n,_,h⟩ := exists_nat_pow_near (le_max_left (1:ℝ) x) (by norm_num : (1:ℝ) < 2)
  exact steps (n+1) x xp xr ((le_max_right _ _).trans h.le) q hq

theorem FourReady.multi (h : FourReady p r K M D) (env : CriticalEnvelope M D)
    (hk : 1 ≤ K) (hq : |(q:ℝ)-(critical:ℝ)| ≤ |(p:ℝ)-(critical:ℝ)|)
    (u : Icc (0:ℝ) 1) (hu : (u:ℝ) ∈ paramSpan q) :
    MultiPower u r (tripleCoeff M D K) := by
  obtain ⟨four,close⟩ := h.interior hq hu
  refine four.toMulti env hk ?_ ?_
  · intro y yp yr
    exact h.point env hk y yp (by linarith only [yp,yr]) u close
  intro y yp yr
  exact h.point env hk y yp (by linarith only [yp,yr]) (unitInterval.symm u)
    (by rwa [reflected_radius])

end
end KiwiLean.R404.Triangular.Pivotal
