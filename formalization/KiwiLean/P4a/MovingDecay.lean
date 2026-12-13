import KiwiLean.P4a.MovingDifference

/-! Uniform exponential decay in the block index. The partial-block
estimate includes the case with no integer test and s=0. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped symmDiff
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {H ε C : ℝ}

def Band (X : ℝ → Ω → ℝ) (P : Measure Ω) (H : ℝ) : Prop :=
  ∀ m s : ℝ, 0 ≤ s → s ≤ 1 → ∀ u v : ℝ, u ≤ v →
    P.real (level X m s v \ level X m s u) ≤ 2*exp H*(v-u)

theorem discrepancy_decay (hh : 0 < H) (hu : H < 1)
    (hg : IsGaussianProcess X P) (hc : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hk : ∀ s t, cov[X s,X t;P] = corr H |s-t|)
    (hx : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hband : Band X P H) (_hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m s : ℝ) (S : Set ℝ) (b : ℝ → ℝ) (A : Set Ω),
      0 ≤ m → 0 ≤ s → s ≤ 1 → observed m s S →
      (s = 1 ∨ ∀ ω ∈ A, X m ω < 0) →
      (∀ t ∈ S, |b t| ≤ C * exp (-ε*m)) →
      P.real (A ∩ (actual X S b ∆ level X m s 0)) ≤
        D * exp (-(min ε (H/4))*m) := by
  let := hg.isProbabilityMeasure
  obtain ⟨K,hK,hmod⟩ := mesh_modulus hh hu hg hc hk hx
  refine ⟨K + 4*exp H*(C+1),by positivity,?_⟩
  intro m s S b A hm hs hs' ho hA hb
  let B := C * exp (-ε*m)
  let d := exp (-m)^(H/4)
  have hd : 0 < d := by unfold d; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have he := discrepancy_subset (H := H) hm hs hs' ho hA hB hb
  have hl := hband m s hs hs' (-(B+d)) (B+d) (by linarith)
  have hw := hmod m (exp (-m)) (exp_pos _) (exp_le_one_iff.mpr (neg_nonpos.mpr hm))
  refine (measureReal_mono he).trans ((measureReal_union_le _ _).trans
    ((add_le_add hw hl).trans ?_))
  let r := exp (-(min ε (H/4))*m)
  have h₁ : B ≤ C*r := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hm)) hC
  have h₂ : d ≤ r := by
    unfold d r
    rw [← exp_mul,show -m*(H/4) = -(H/4)*m by ring]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hm)
  change K*d + 2*exp H*(B+d - -(B+d)) ≤ (K + 4*exp H*(C+1))*r
  linarith only [mul_le_mul_of_nonneg_left h₁ (exp_pos H).le,
    mul_le_mul_of_nonneg_left h₂ (exp_pos H).le,mul_le_mul_of_nonneg_left h₂ hK.le]

def barrier (H : ℝ) (f : ℝ → ℝ) (t : ℝ) := exp (-H*t) * f (exp t)

lemma barrier_bound {f : ℝ → ℝ} {m t : ℝ} (he : 0 < ε) (hc : 0 ≤ C) (ht : m ≤ t)
    (hf : |f (exp t)| ≤ C * exp t ^ (H-ε)) :
    |barrier H f t| ≤ C * exp (-ε*m) := by
  rw [barrier,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hf (exp_pos _).le).trans ?_
  rw [mul_left_comm,← exp_mul,← exp_add,show -H*t + t*(H-ε) = -ε*t by ring]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr he.le))) hc

theorem physical_bound {f : ℝ → ℝ} {m s : ℝ} (he : 0 < ε) (hc : 0 ≤ C)
    (hm : 0 ≤ m) (hf : ∀ u : ℝ, 1 ≤ u → |f u| ≤ C * u^(H-ε)) :
    ∀ t ∈ Icc m (m+s), |barrier H f t| ≤ C * exp (-ε*m) := by
  intro t ht
  exact barrier_bound he hc ht.1 (hf _ (one_le_exp_iff.mpr (hm.trans ht.1)))

theorem integer_bound {f : ℝ → ℝ} {m s : ℝ} (he : 0 < ε) (hc : 0 ≤ C)
    (hf : ∀ n : ℕ, 0 < n → |f n| ≤ C * (n:ℝ)^(H-ε)) :
    ∀ t ∈ logGrid m s, |barrier H f t| ≤ C * exp (-ε*m) := by
  rintro t ⟨ht,n,hn,rfl⟩
  apply barrier_bound he hc ht.1
  rw [exp_log (by exact_mod_cast hn : 0 < (n:ℝ))]
  exact hf n hn

#print axioms discrepancy_decay
#print axioms physical_bound
#print axioms integer_bound
end
end KiwiLean.P4a.Moving
