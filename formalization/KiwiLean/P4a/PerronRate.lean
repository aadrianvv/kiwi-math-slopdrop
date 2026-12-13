import KiwiLean.P4a.PerronAsymptotic
import KiwiLean.P4a.LevelExpansion
import KiwiLean.P4a.MolchanExponent

/-! Pin the unit-time eigenvalue of the actual operator family appearing
in a physical level-one sandwich. No change of density version is made. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter KiwiLean.P4b
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}
    {T : ℝ → Op μ} {g f x y : V μ} {θ δ K H : ℝ}

/-- The given unit-time operator itself has this eigenvalue. -/
def Priced (T : ℝ → Op μ) (H : ℝ) : Prop :=
  ∃ f : V μ, 0 ≤ f ∧ f ≠ 0 ∧ T 1 f = exp (-(1-H)) • f

theorem read_eigenvalue {q r : ℝ} (hf : 0 ≤ f) (hn : f ≠ 0)
    (hg : ∀ᵐ w ∂μ, 0 < g w) (hr : T 1 f = q • f)
    (hl : ∀ x, ⟪g,T 1 x⟫ = r * ⟪g,x⟫) : q = r := by
  have he := hl f
  rw [hr,real_inner_smul_right] at he
  exact mul_right_cancel₀ (pair_pos hg hf hn).ne' he

theorem Priced.rate (h : Priced T H) (hg : ∀ᵐ w ∂μ, 0 < g w)
    (hl : ∀ s : ℝ, 0 < s → ∀ x, ⟪g,T s x⟫ = exp (-θ*s) * ⟪g,x⟫) :
    θ = 1-H := by
  obtain ⟨v,hv,hn,hr⟩ := h
  have he := read_eigenvalue (T := T) hv hn hg hr (hl 1 zero_lt_one)
  rw [mul_one,exp_eq_exp,neg_inj] at he
  exact he.symm

theorem Asymptotic.sandwich (a : Asymptotic T θ δ K f g)
    (hx : 0 ≤ x) (hx' : x ≠ 0) (hy : 0 ≤ y) (hy' : y ≠ 0) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ s : ℝ, 0 < s →
      |exp (θ*s) * ⟪x,T s y⟫ - C| ≤ M * exp (-δ*s) := by
  have hp := pair_pos a.g_pos hy hy'
  have hq : 0 < ⟪x,f⟫ := by
    rw [real_inner_comm]
    exact pair_pos a.f_pos hx hx'
  refine ⟨⟪g,y⟫ * ⟪x,f⟫,‖x‖ * (K * ‖y‖),mul_pos hp hq,
    mul_pos (norm_pos_iff.mpr hx') (mul_pos a.bound (norm_pos_iff.mpr hy')),?_⟩
  intro s hs
  rw [← real_inner_smul_right,← real_inner_smul_right,← inner_sub_right,mul_assoc]
  exact (abs_real_inner_le_norm x _).trans
    (mul_le_mul_of_nonneg_left (a.approx s hs y) (norm_nonneg _))

theorem Flow.priced (h : Flow T) (F : FBM H) (h₀ : 0 < H) (h₁ : H < 1)
    (hx' : x ≠ 0) (hy' : y ≠ 0) (hx : ∀ᵐ w ∂μ, 0 ≤ x w) (hy : ∀ᵐ w ∂μ, 0 ≤ y w)
    (he : ∀ s : ℝ, 0 < s → survivalProb F (exp s) = ⟪x,T s y⟫) :
    Priced T H := by
  obtain ⟨θ,δ,K,f,g,a⟩ := h.asymptotic
  obtain ⟨C,M,hC,hM,hs⟩ := a.sandwich ((Lp.coeFn_nonneg _).mp hx) hx'
    ((Lp.coeFn_nonneg _).mp hy) hy'
  have hp : Expansion (survivalProb F) θ C δ := by
    refine Expansion.of_log hM ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hpos
    rw [he _ hpos]
    exact hs s hpos
  have hθ := Molchan.exponent F h₀ h₁ (Expansion.hasLevelRate hp hC a.decay)
  obtain ⟨q,v,w,e⟩ := h.principal
  have hv : 0 ≤ v := (Lp.coeFn_nonneg _).mp (e.f_pos.mono fun _ h' ↦ h'.le)
  have heq := read_eigenvalue (T := T) hv e.nonzero a.g_pos e.right (a.left h zero_lt_one)
  rw [mul_one,hθ] at heq
  exact ⟨v,hv,e.nonzero,by rw [e.right,heq]⟩

#print axioms Priced.rate
#print axioms Flow.priced
end
end KiwiLean.P4a.Perron
