import KiwiLean.R411.CollarSplit

/-! # From alternating contacts and saturated slopes to the cone

The slope bound is needed only through the last contact. Monotonicity
of the piece index allows repeated values, so no regularity or strict
interlacing of knots is used.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Spline

def Saturated (n m : ℕ) (b l : ℝ) (G : ℝ → ℝ) :=
  ∃ J : ℝ → ℕ, MonotoneOn J (Icc b l) ∧ (∀ t ∈ Icc b l, J t ≤ m) ∧
    ∀ x ∈ Icc b l, ∀ y ∈ Icc b l, x ≤ y → J x = J y →
      (-1:ℝ)^(n+J x) * (iteratedDeriv (n-1) G y - iteratedDeriv (n-1) G x) = sigma n * (y-x)

def Alternant (n : ℕ) (L b : ℝ) :=
  ∃ (G : ℝ → ℝ) (l : ℝ) (m : ℕ) (Y : ℕ → ℝ), Frozen n L b G ∧ l ≤ L ∧
    Saturated n m b l G ∧ (∀ i < n+m, Y i ∈ Icc 0 l) ∧
    (∀ i < n+m, ∀ j < n+m, i < j → Y i < Y j) ∧
    ∀ i < n+m, G (Y i) = (-1:ℝ)^i

variable {F G : ℝ → ℝ} {Y : ℕ → ℝ} {n m q : ℕ} {b L l ρ : ℝ}

theorem Saturated.blocks (h : Saturated n m b l G) (hg : Frozen n L b G)
    (hf : Frozen n L b F) (hb : 0 ≤ b) (hl : l ≤ L) (hr : |ρ| < 1) :
    ¬ Slopes (iteratedDeriv (n-1) (G + fun t => ρ * F t)) b l (-((-1:ℝ)^n)) (m+1) := by
  obtain ⟨J,hJ,hbound,hslope⟩ := h
  rintro ⟨x,hm,ho,hs⟩
  have hh : ContDiff ℝ (n-1:ℕ) (fun t => ρ * F t) := contDiff_const.mul hf.1.1
  have he (i : ℕ) (hi : i ≤ m+1) : i ≤ J (x i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have h₁ := hm i (by omega)
      have h₂ := hm (i+1) hi
      have h₃ := ho i hi
      have h₄ := hJ h₁ h₂ h₃.le
      have h₅ := ih (by omega)
      by_contra! h'
      have h₆ := hslope _ h₁ _ h₂ h₃.le (by omega)
      rw [show J (x i) = i by omega] at h₆
      have hp := hs i hi
      rw [iteratedDeriv_add hg.1.1.contDiffAt hh.contDiffAt,iteratedDeriv_const_mul_field,
        iteratedDeriv_add hg.1.1.contDiffAt hh.contDiffAt,iteratedDeriv_const_mul_field,
        neg_mul,←pow_add] at hp
      let v := iteratedDeriv (n-1) F (x (i+1)) - iteratedDeriv (n-1) F (x i)
      have hv : |v| ≤ sigma n * (x (i+1)-x i) := by
        have ht := hf.1.2.2 (x (i+1)) ⟨hb.trans h₂.1,h₂.2.trans hl⟩
          (x i) ⟨hb.trans h₁.1,h₁.2.trans hl⟩
        rwa [abs_of_pos (sub_pos.mpr h₃)] at ht
      have hu : -((-1:ℝ)^(n+i) * ρ * v) ≤ sigma n * (x (i+1)-x i) := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr.le).trans hv
      unfold v at hu
      linarith only [hu,h₆,hp]
  exact (Nat.not_succ_le_self m) ((he _ le_rfl).trans (hbound _ (hm _ le_rfl)))

theorem perturb_initial (hg : Frozen n L b G) (hf : Frozen n L b F)
    (hb : 0 ≤ b) (hl : l ≤ L) (hr : |ρ| < 1)
    (loc : Locations n m q b l Y) (sat : Saturated n m b l G)
    (contacts : ∀ i < n+m, G (Y i) = (-1:ℝ)^i) :
    InitialCone n b (G + fun t => ρ * F t) := by
  have hh : ContDiff ℝ (n-1:ℕ) (fun t => ρ * F t) := contDiff_const.mul hf.1.1
  apply loc.initial (F := G + fun t => ρ * F t) (hg.1.1.add hh) _ (sat.blocks hg hf hb hl hr)
  · intro i hi
    have hm := loc.mem i hi
    have hu : |(-1:ℝ)^i * (ρ * F (Y i))| < 1 := by
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hf.1.2.1 _ ⟨hm.1,hm.2.trans hl⟩)).trans_lt hr
    rw [Pi.add_apply,contacts _ hi,mul_add,←sq,←sq_abs,abs_pow,abs_neg,abs_one,one_pow,one_pow]
    linarith only [(abs_lt.mp hu).1]
  · intro t ht
    rw [iteratedDeriv_add hg.1.1.contDiffAt hh.contDiffAt,iteratedDeriv_const_mul_field,
      iteratedDeriv_add hg.1.1.contDiffAt hh.contDiffAt,iteratedDeriv_const_mul_field,
      hf.2 t ht,hg.2 t ht]

#print axioms perturb_initial
end KiwiLean.R411.Collar
