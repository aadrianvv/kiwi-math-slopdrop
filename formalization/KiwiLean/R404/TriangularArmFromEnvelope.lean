import KiwiLean.R404.TriangularCriticalEnvelope

/-!
# Recover both one-arm inputs from the half-scale estimate

A max-norm test at radius t implies Euclidean reach to t/4.
Thus all tests through 2r can be controlled from the point upper
bound through r/2. For annuli the gluing estimate is used at the
larger of the given and critical Bernoulli parameters.
-/

namespace KiwiLean.R404.Triangular.Pivotal

open KiwiLean.R398.Arm MeasureTheory Set Real
noncomputable section

/-- Only the multi-arm upper estimates. There is no assumption on
a one-arm probability at any scale or on near-critical circuits. -/
structure MultiPower (p : Icc (0:ℝ) 1) (r K : ℝ) : Prop where
  four : ∀ x : Site, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ 2*r →
    (siteLaw p).real {ω | FourBox ω x k} ≤ K*(k:ℝ)^(-(5/4:ℝ))
  three : ∀ x : Site, ∀ s t : ℕ, 2 ≤ s → s ≤ t → (t:ℝ) ≤ 2*r →
    (siteLaw p).real {ω | ThreeAnnulus ω x s t} ≤ K*((s:ℝ)/(t:ℝ))^(5/16:ℝ)

def halfArm (p : Icc (0:ℝ) 1) (r M : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → u ≤ r/2 → u^armExponent * euclideanArmProb p u ≤ M+1

def sourceCoeff (M : ℝ) := (M+1)*(4:ℝ)^armExponent

def completeCoeff (M D K : ℝ) :=
  max K (max (sourceCoeff M) (max ((20:ℝ)^armExponent) (sourceCoeff M / D)))

theorem completeCoeff_ge (M D K : ℝ) : K ≤ completeCoeff M D K := le_max_left _ _

variable {p q : Icc (0:ℝ) 1} {r M D K : ℝ}

theorem MultiPower.mono (h : MultiPower p r K) {u : ℝ} (ur : u ≤ r) :
    MultiPower p u K where
  four x k hk hu := h.four x k hk (by linarith)
  three x s t hs st hu := h.three x s t hs st (by linarith)

theorem halfArm.full (h : halfArm p r M) {t : ℕ} (ht : 1 ≤ t) (tr : (t:ℝ) ≤ 2*r) :
    (siteLaw p).real (fullPlaneArm 0 t) ≤ sourceCoeff M * (t:ℝ)^(-armExponent) := by
  have tp : 0 < (t:ℝ) := by positivity
  have u : 0 < (t:ℝ)/4 := by positivity
  have sub : fullPlaneArm 0 t ⊆ {ω | EuclideanArm ((t:ℝ)/4) ω} := by
    rintro ω ⟨y,hy,w⟩
    refine ⟨y,mem_originCluster_iff_walk.mpr w,?_⟩
    have le : (t:ℝ) ≤ (siteRadius y:ℝ) := by
      exact_mod_cast (show t ≤ siteRadius y by simpa [latticeDist] using hy)
    linarith only [tp,le,latticeRadius_le_twice_euclidean y]
  refine (measureReal_mono (μ := siteLaw p) sub).trans ?_
  have est := h _ u (by linarith only [tr])
  rw [sourceCoeff,mul_assoc,Real.rpow_neg tp.le,← div_eq_mul_inv]
  have eq : (4:ℝ)^armExponent / (t:ℝ)^armExponent = ((t:ℝ)/4)^(-armExponent) := by
    rw [Real.rpow_neg u.le, Real.div_rpow tp.le (by norm_num : (0:ℝ)≤4),inv_div]
  rw [eq,Real.rpow_neg u.le,← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos u _)).mpr (by rw [mul_comm];exact est)

theorem CriticalEnvelope.annular (env : CriticalEnvelope M D) (pq : (p:ℝ) ≤ q)
    (cq : (critical:ℝ) ≤ q) (h : halfArm q r M)
    {s t : ℕ} (hs : 2 ≤ s) (st : s ≤ t) (tr : (t:ℝ) ≤ 2*r) :
    (siteLaw p).real {ω | OpenAnnulus ω 0 s t} ≤
      completeCoeff M D K*((s:ℝ)/(t:ℝ))^armExponent := by
  have sp : 0 < (s:ℝ) := by positivity
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have pos := env.pos
  have a : 0 ≤ armExponent := by norm_num [armExponent]
  have nn := Real.rpow_nonneg (div_nonneg sp.le tp.le) armExponent
  by_cases large : 20*s < t
  · have cmp := ((mul_le_mul_of_nonneg_right (env.cost s hs)
        (show 0 ≤ (siteLaw p).real {ω | OpenAnnulus ω 0 s t} from measureReal_nonneg)).trans
        (annular_by_point large pq cq)).trans (h.full (by omega) tr)
    calc
      _ ≤ sourceCoeff M*(t:ℝ)^(-armExponent)/(D*(s:ℝ)^(-armExponent)) :=
        (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact cmp)
      _ = sourceCoeff M / D * ((s:ℝ)/(t:ℝ))^armExponent := by
        rw [Real.div_rpow sp.le tp.le, Real.rpow_neg sp.le, Real.rpow_neg tp.le]
        simp only [div_eq_mul_inv,mul_inv,inv_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) nn
  have range : (t:ℝ) ≤ 20*s := by exact_mod_cast (not_lt.mp large)
  have bd : 1 ≤ 20*((s:ℝ)/(t:ℝ)) := by
    rw [← mul_div_assoc]
    exact (one_le_div tp).mpr range
  refine measureReal_le_one.trans ?_
  have low := Real.one_le_rpow bd a
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤20) (by positivity)] at low
  exact low.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) nn)

theorem CriticalEnvelope.armPower (env : CriticalEnvelope M D) (hk : 1 ≤ K)
    (lo : 1/4 ≤ (p:ℝ)) (hi : (p:ℝ) ≤ 3/4) (multi : MultiPower p r K)
    (h : halfArm p r M) : ArmPower p r (completeCoeff M D K) := by
  refine ⟨lo,hi,hk.trans (completeCoeff_ge _ _ _),?_,?_,?_,?_⟩
  · intro t ht tr
    exact (h.full ht tr).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · intro s t hs st tr
    rcases le_total (critical:ℝ) (p:ℝ) with cp|pc
    · exact env.annular le_rfl cp h hs st tr
    have prior : halfArm critical r M :=
      fun x hx _ => (env.prior x hx).trans (by linarith)
    exact env.annular pc le_rfl prior hs st tr
  · intro x k h₁ h₂
    exact (multi.four x k h₁ h₂).trans (mul_le_mul_of_nonneg_right
      (completeCoeff_ge _ _ _) (by positivity))
  · intro x s t h₁ h₂ h₃
    exact (multi.three x s t h₁ h₂ h₃).trans (mul_le_mul_of_nonneg_right
      (completeCoeff_ge _ _ _) (by positivity))

end
end KiwiLean.R404.Triangular.Pivotal
