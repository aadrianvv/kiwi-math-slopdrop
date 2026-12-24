import KiwiLean.R411.FrozenSeparation

/-! # Recovering contact signs from localized continuous tests

A nonnegative test function with a nonzero dual value forces a contact
of the corresponding sign somewhere in its closed supporting interval.
No representation of the functional by a measure is needed.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set

variable {n : ℕ} {L b E u s a c : ℝ} {μ : StrongDual ℝ (Values L)} {F : ℝ → ℝ}

theorem Support.test_bound (h : Support n L b E μ u) (f : Values L)
    {r : ℝ} (hr : 0 < r) (hf : ∀ x, |f x| ≤ r) : μ f ≤ r*u := by
  have hh : ‖r⁻¹ • f‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    exact (f.norm_le hr.le).mpr fun x => by rw [Real.norm_eq_abs]; exact hf x
  have ht := h.upper _ hh
  rwa [map_smul,smul_eq_mul,inv_mul_le_iff₀ hr] at ht

theorem Support.active (h : Support n L b (Objective n F) μ u) (hf : Frozen n L b F) :
    μ (trace L F hf.1.1.continuous) = u := by
  apply le_antisymm _ (h.lower F hf.regular le_rfl)
  apply h.upper
  rw [ContinuousMap.norm_le _ (by norm_num)]
  intro x
  rw [Real.norm_eq_abs]
  exact hf.1.2.1 _ x.property

theorem Support.contact (h : Support n L b (Objective n F) μ u) (hf : Frozen n L b F)
    (hs : |s| = 1) (f : Values L) (hp : ∀ x, 0 ≤ f x)
    (hz : ∀ x : Segment L, (x:ℝ) ∉ Icc a c → f x = 0)
    (hu : 0 < s*μ f) :
    ∃ x ∈ Icc 0 L ∩ Icc a c, F x = s := by
  let S := Icc (0:ℝ) L ∩ Icc a c
  have hne : S.Nonempty := by
    by_contra hn
    have he : f = 0 := ContinuousMap.ext fun x => hz x fun hx => hn ⟨_,x.property,hx⟩
    rw [he,map_zero,mul_zero] at hu
    exact (lt_irrefl _ hu)
  obtain ⟨t,ht,hm⟩ := (isCompact_Icc.inter_right isClosed_Icc).exists_isMaxOn hne
    (show Continuous (fun x => s*F x) from continuous_const.mul hf.1.1.continuous).continuousOn
  have hs' : s*s = 1 := by rw [←sq,←sq_abs,hs,one_pow]
  have hB (x : ℝ) (hx : x ∈ Icc 0 L) : |s*F x| ≤ 1 := by
    rw [abs_mul,hs,one_mul]; exact hf.1.2.1 _ hx
  by_contra! hno
  have ht' : s*F t < 1 := by
    apply lt_of_le_of_ne ((le_abs_self _).trans (hB t ht.1))
    intro he
    exact hno _ ht (by rw [←one_mul (F t),←hs',mul_assoc,he,mul_one])
  let ε := (1-s*F t)/(1+‖f‖)
  have he : 0 < ε := div_pos (sub_pos.mpr ht') (by positivity)
  have hl : s*F t + ε*‖f‖ ≤ 1 := by
    have hh : ε*(1+‖f‖) = 1-s*F t := div_mul_cancel₀ _ (by positivity)
    linarith
  let g := trace L F hf.1.1.continuous
  have hh : ‖g + (s*ε) • f‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ (by norm_num)]
    intro x
    rw [Real.norm_eq_abs]
    change |F x + (s*ε)*f x| ≤ 1
    have ha : s*(F x + s*ε*f x) = s*F x + ε*f x := by
      linear_combination ε*f x*hs'
    rw [←one_mul |F x + s*ε*f x|,←hs,←abs_mul,ha,hs,abs_le]
    constructor
    · exact (abs_le.mp (hB x x.property)).1.trans (le_add_of_nonneg_right
        (mul_nonneg he.le (hp x)))
    by_cases hx : (x:ℝ) ∈ Icc a c
    · have h₁ : s * F x ≤ s * F t := hm (show (x:ℝ) ∈ S from ⟨x.property,hx⟩)
      have h₂ : f x ≤ ‖f‖ := (le_abs_self _).trans (by rw [←Real.norm_eq_abs]; exact f.norm_coe_le_norm x)
      exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ he.le)).trans hl
    · rw [hz x hx,mul_zero,add_zero]
      exact (abs_le.mp (hB x x.property)).2
  have he' := h.upper _ hh
  have hv : μ g = u := h.active hf
  rw [map_add,map_smul,smul_eq_mul,hv] at he'
  linarith only [he',mul_pos he hu]

#print axioms Support.contact
end KiwiLean.R411.Collar
