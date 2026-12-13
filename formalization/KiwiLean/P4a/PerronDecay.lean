import KiwiLean.P4a.PerronGap
import KiwiLean.P4a.PerronLine

/-! Two-step gauge contraction implies exponential L² decay in real
time, with no regularity of the operators at the origin assumed. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}
    {T : ℝ → Op μ} {A : Op μ} {g f : V μ} {q θ d δ : ℝ}

theorem Flow.center_decay (h : Flow T) (hθ : 0 ≤ θ)
    (he : A = exp θ • T 1) (hi : ∀ x, ⟪g,A x⟫ = ⟪g,x⟫)
    (hd : 0 < d) (hp : 0 < δ)
    (hr : ∀ x, ⟪g,x⟫ = 0 →
      exp (δ*2) * gauge g d (A (A x)) ≤ gauge g d x) :
    ∀ s : ℝ, 0 < s → ∀ x, ⟪g,x⟫ = 0 →
      exp ((θ+δ)*s) * ‖T s x‖ ≤ exp ((θ+δ)*2) / d * gauge g d x := by
  let C := exp ((θ+δ)*2) / d
  have hc : 0 < C := by unfold C; positivity
  have hstep (n : ℕ) : ∀ s : ℝ, 0 < s → s ≤ n*2 → ∀ x, ⟪g,x⟫ = 0 →
      exp ((θ+δ)*s) * ‖T s x‖ ≤ C * gauge g d x := by
    induction n with
    | zero =>
      intro s hs hs'
      simp only [Nat.cast_zero,zero_mul] at hs'
      exact (hs.not_ge hs').elim
    | succ n ih =>
      intro s hs hs' x hx
      rcases le_or_gt s 2 with h₂|h₂
      · have hb := mul_le_mul (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ θ+δ)))
          (h.norm_le hs x) (norm_nonneg _) (exp_pos _).le
        refine hb.trans (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left (le_max_left (d*‖x‖) (mass g x)) hc.le))
        unfold C
        rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']
      have hs₀ := sub_pos.mpr h₂
      rw [Nat.cast_succ,add_mul,one_mul] at hs'
      have hxy : ⟪g,A (A x)⟫ = 0 := by rw [hi,hi,hx]
      have hih := ih (s-2) hs₀ (by linarith) (A (A x)) hxy
      have hy : T (s-2) (A (A x)) = exp (θ*2) • T s x := by
        rw [he,_root_.smul_apply,_root_.smul_apply,map_smul,map_smul,map_smul,
          smul_smul,← exp_add,← h.apply_add zero_lt_one zero_lt_one,
          ← h.apply_add hs₀ (by norm_num : (0:ℝ) < 1+1)]
        rw [show θ+θ=θ*2 by ring,show s-2+(1+1)=s by ring]
      rw [hy,norm_smul,Real.norm_of_nonneg (exp_pos _).le] at hih
      calc
        _ = exp (δ*2) * (exp ((θ+δ)*(s-2)) * (exp (θ*2) * ‖T s x‖)) := by
          rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
          congr 2
          ring
        _ ≤ exp (δ*2) * (C * gauge g d (A (A x))) :=
          mul_le_mul_of_nonneg_left hih (exp_pos _).le
        _ ≤ _ := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hr _ hx) hc.le
  intro s hs
  obtain ⟨n,hn⟩ := exists_nat_gt s
  exact hstep n s hs (by linarith)

theorem Flow.decay (h : Flow T) (e : Principal (T 1) q f g)
    (hθ : 0 ≤ θ) (hm : ∀ s, 0 < s → exp (θ*s) • T s f = f) :
    ∃ d δ : ℝ, 0 < d ∧ 0 < δ ∧
      ∀ s : ℝ, 0 < s → ∀ x, ⟪g,x⟫ = 0 →
      exp ((θ+δ)*s) * ‖T s x‖ ≤ exp ((θ+δ)*2) / d * gauge g d x := by
  let A : Op μ := q⁻¹ • T 1
  have ha : IsCompactOperator A := h.compact.smul q⁻¹
  have hv := hm 1 zero_lt_one
  rw [mul_one,e.right,smul_smul] at hv
  have he : exp θ * q = 1 :=
    smul_left_injective ℝ e.nonzero (hv.trans (one_smul ℝ f).symm)
  have he' : A = exp θ • T 1 := by rw [eq_inv_of_mul_eq_one_left he]
  obtain ⟨d,r,hd,hr,hr',hg⟩ := gauge_gap ha
    ((h.improve 1 zero_lt_one).scale (inv_pos.mpr e.pos)) e.g_pos e.fixed_left
  let δ := -log r / 2
  have hp : 0 < δ := div_pos (neg_pos.mpr (log_neg hr hr')) (by norm_num)
  refine ⟨d,δ,hd,hp,h.center_decay hθ he' e.fixed_left hd hp ?_⟩
  intro x hx
  unfold δ
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_neg,exp_log hr,← div_eq_inv_mul,
    div_le_iff₀ hr,mul_comm]
  exact hg x hx

#print axioms Flow.decay
end
end KiwiLean.P4a.Perron
