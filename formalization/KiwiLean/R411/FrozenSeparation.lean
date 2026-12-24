import KiwiLean.R411.FrozenMaximizer
import Mathlib.Analysis.LocallyConvex.Separation

/-! # A supporting functional on the frozen class

Separate the open unit ball of continuous functions from all admissible
jets with endpoint objective at least the maximum, ignoring the amplitude
constraint on the latter set. A polynomial perturbation excludes equality
in the open ball. This avoids any duality statement about L∞.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Spline Polynomial

abbrev Segment (L : ℝ) := Icc (0:ℝ) L
abbrev Values (L : ℝ) := C(Segment L,ℝ)

def trace (L : ℝ) (F : ℝ → ℝ) (hf : Continuous F) : Values L :=
  ⟨fun x => F x.val,hf.comp continuous_subtype_val⟩

structure Regular (n : ℕ) (L b : ℝ) (F : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (n-1:ℕ) F
  lip : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
    |iteratedDeriv (n-1) F x - iteratedDeriv (n-1) F y| ≤ sigma n * |x-y|
  flat : ∀ t ∈ Icc 0 b, iteratedDeriv (n-1) F t = iteratedDeriv (n-1) F b

structure Support (n : ℕ) (L b E : ℝ) (μ : StrongDual ℝ (Values L)) (u : ℝ) : Prop where
  pos : 0 < u
  upper : ∀ f : Values L, ‖f‖ ≤ 1 → μ f ≤ u
  lower : ∀ (F : ℝ → ℝ) (hf : Regular n L b F), E ≤ Objective n F →
    u ≤ μ (trace L F hf.smooth.continuous)

variable {n : ℕ} {L b E a c : ℝ} {F G : ℝ → ℝ}

theorem Frozen.regular (hf : Frozen n L b F) : Regular n L b F :=
  ⟨hf.1.1,hf.1.2.2,hf.2⟩

theorem Regular.mix (hf : Regular n L b F) (hg : Regular n L b G)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (he : a+c = 1) :
    Regular n L b (fun x => a*F x + c*G x) ∧
      Objective n (fun x => a*F x + c*G x) = a*Objective n F + c*Objective n G := by
  have hf' : ContDiff ℝ (n-1:ℕ) (fun x => a*F x) := contDiff_const.mul hf.smooth
  have hg' : ContDiff ℝ (n-1:ℕ) (fun x => c*G x) := contDiff_const.mul hg.smooth
  have hj (x : ℝ) : iteratedDeriv (n-1) (fun x => a*F x + c*G x) x =
      a*iteratedDeriv (n-1) F x + c*iteratedDeriv (n-1) G x := by
    change iteratedDeriv (n-1) ((fun x => a*F x) + (fun x => c*G x)) x = _
    rw [iteratedDeriv_add hf'.contDiffAt hg'.contDiffAt,iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
  refine ⟨⟨hf'.add hg',?_,?_⟩,hj 0⟩
  · intro x hx y hy
    rw [hj,hj,add_sub_add_comm,←mul_sub,←mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hc]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hf.lip x hx y hy) ha)
      (mul_le_mul_of_nonneg_left (hg.lip x hx y hy) hc)).trans_eq ?_
    rw [←add_mul,he,one_mul]
  · intro x hx
    rw [hj,hj,hf.flat x hx,hg.flat x hx]

theorem Regular.plus (hf : Regular n L b F) (hg : ContDiff ℝ (n-1:ℕ) G)
    (hg' : ∀ x, iteratedDeriv (n-1) G x = c) : Regular n L b (F+G) ∧
    Objective n (F+G) = Objective n F+c := by
  have hj (x : ℝ) : iteratedDeriv (n-1) (F+G) x = iteratedDeriv (n-1) F x+c := by
    rw [iteratedDeriv_add hf.smooth.contDiffAt hg.contDiffAt,hg']
  refine ⟨⟨hf.smooth.add hg,?_,?_⟩,hj 0⟩
  · intro x hx y hy
    rw [hj,hj,add_sub_add_right_eq_sub]
    exact hf.lip x hx y hy
  · intro x hx
    rw [hj,hj,hf.flat x hx]

theorem Maximizer.no_slack (hf : Maximizer n L b F) (hg : Regular n L b G)
    (he : Objective n F ≤ Objective n G) : 1 ≤ ‖trace L G hg.smooth.continuous‖ := by
  by_contra! h
  let T := trace L G hg.smooth.continuous
  let P (x : ℝ) := (X^(n-1):ℝ[X]).eval x
  have hp := Alternation.smooth_eval (X^(n-1)) (n-1)
  let R := trace L P hp.continuous
  let ε := (1-‖T‖)/(1+‖R‖)
  have he' : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  have hn : ‖T‖ + ε*‖R‖ ≤ 1 := by
    have hh : ε*(1+‖R‖) = 1-‖T‖ := div_mul_cancel₀ _ (by positivity)
    linarith
  have hd (x : ℝ) : iteratedDeriv (n-1) (fun y => ε * P y) x = ε*((n-1).factorial:ℝ) := by
    rw [iteratedDeriv_const_mul_field]
    unfold P
    rw [eval_iterated_deriv]
    simp [iterate_derivative_X_pow_eq_natCast_mul,Nat.descFactorial_self]
  obtain ⟨hu,hv⟩ := hg.plus (contDiff_const.mul hp) hd
  have ht : Frozen n L b (G + fun y => ε*P y) := by
    refine ⟨⟨hu.smooth,?_,hu.lip⟩,hu.flat⟩
    intro x hx
    rw [Pi.add_apply]
    have h₁ : |G x| ≤ ‖T‖ := by rw [←Real.norm_eq_abs]; exact T.norm_coe_le_norm ⟨x,hx⟩
    have h₂ : |P x| ≤ ‖R‖ := by rw [←Real.norm_eq_abs]; exact R.norm_coe_le_norm ⟨x,hx⟩
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos he']
    exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ he'.le)).trans hn
  have hh := hf.2 _ ht
  rw [hv] at hh
  linarith [show 0 < ε*((n-1).factorial:ℝ) by positivity]

theorem support_exists (hf : Maximizer n L b F) :
    ∃ (μ : StrongDual ℝ (Values L)) (u : ℝ), Support n L b (Objective n F) μ u := by
  let S := {f : Values L | ∃ (G : ℝ → ℝ) (hg : Regular n L b G),
    Objective n F ≤ Objective n G ∧ trace L G hg.smooth.continuous = f}
  have hc : Convex ℝ S := by
    rintro _ ⟨G,hg,he,rfl⟩ _ ⟨H,hh,he',rfl⟩ a c ha hc heq
    obtain ⟨hv,hu⟩ := hg.mix hh ha hc heq
    refine ⟨_,hv,?_,rfl⟩
    rw [hu]
    exact (show Objective n F = a*Objective n F+c*Objective n F by
      rw [←add_mul,heq,one_mul]).le.trans
        (add_le_add (mul_le_mul_of_nonneg_left he ha) (mul_le_mul_of_nonneg_left he' hc))
  have hd : Disjoint (Metric.ball (0:Values L) 1) S := by
    rw [Set.disjoint_left]
    rintro _ h ⟨G,hg,he,rfl⟩
    rw [Metric.mem_ball,dist_zero_right] at h
    exact h.not_ge (hf.no_slack hg he)
  obtain ⟨μ,u,h₁,h₂⟩ := geometric_hahn_banach_open (convex_ball _ _) Metric.isOpen_ball hc hd
  refine ⟨μ,u,⟨by simpa using h₁ 0 (Metric.mem_ball_self (by norm_num)),?_,
    fun G hg he => h₂ _ ⟨G,hg,he,rfl⟩⟩⟩
  have hh : closure (Metric.ball (0:Values L) 1) ⊆ {f | μ f ≤ u} :=
    closure_minimal (fun f hf => (h₁ f hf).le) (isClosed_le μ.continuous continuous_const)
  rw [closure_ball _ one_ne_zero] at hh
  exact fun f h => hh (by rwa [Metric.mem_closedBall,dist_zero_right])

#print axioms support_exists
end KiwiLean.R411.Collar
