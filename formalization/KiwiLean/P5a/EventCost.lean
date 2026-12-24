import KiwiLean.P5a.EventCoupling
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! No physical time is needed. The conditional variance L·U paid for
one common move is simultaneously the expected loss of each clock's
remaining variance. Truncating which launches are charged controls the
one outstanding residual without assuming a third moment. -/
namespace KiwiLean.P5a.Crossing
open Finset MeasureTheory
noncomputable section

namespace Gap
variable (A B : Gap)

/-- Remaining second-moment budget after displacement y from the
current position, zero at either original endpoint. -/
def residual (y : ℝ) : ℝ := (A.l+y)*(A.u-y)

def variance : ℝ := A.l*A.u

def price : ℝ := (A.meet B).variance

def average (f : ℝ → ℝ) : ℝ := (A.u * f (-A.l) + A.l * f A.u) / (A.l+A.u)

theorem exit_eq_map : A.exit = (coin A.left A.right).map A.endpoint := by
  unfold exit mix PMF.map
  congr 1
  funext b
  cases b <;> rfl

theorem exit_integral {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂A.exit.toMeasure) = A.average f := by
  have hm : Measurable A.endpoint := measurable_of_countable _
  rw [A.exit_eq_map,← PMF.toMeasure_map _ _ hm,
    integral_map hm.aemeasurable hf.aestronglyMeasurable,PMF.integral_eq_sum,
    Fintype.sum_bool]
  change (ENNReal.ofReal (A.l/(A.l+A.u))).toReal • f A.u +
    (ENNReal.ofReal (A.u/(A.l+A.u))).toReal • f (-A.l) = A.average f
  have hl := A.left
  have hu := A.right
  rw [smul_eq_mul,smul_eq_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),average]
  ring

theorem coupled_integral {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ p, f p.1 ∂(A.coupled B).toMeasure) = (A.meet B).average f := by
  have he : (A.coupled B).toMeasure.map Prod.fst = (A.meet B).exit.toMeasure := by
    rw [PMF.toMeasure_map _ _ measurable_fst,(A.marginals B).1]
  rw [← (A.meet B).exit_integral hf,← he,
    integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem average_square : A.average (fun y ↦ y^2) = A.variance := by
  rw [average,variance,div_eq_iff (add_pos A.left A.right).ne']
  ring

theorem cost : B.average A.residual + B.variance = A.variance := by
  unfold average residual variance
  have hh := (add_pos B.left B.right).ne'
  field_simp
  ring

theorem shared_cost :
    (A.meet B).average A.residual + A.price B = A.variance ∧
    (A.meet B).average B.residual + A.price B = B.variance :=
  ⟨A.cost (A.meet B),B.cost (A.meet B)⟩

/-- Both losses are integrated against the very same joint PMF. -/
theorem conditional_cost :
    (∫ p, A.residual p.1 ∂(A.coupled B).toMeasure) + A.price B = A.variance ∧
    (∫ p, B.residual p.1 ∂(A.coupled B).toMeasure) + A.price B = B.variance := by
  have hm (C : Gap) : Measurable C.residual := by unfold residual; fun_prop
  rw [A.coupled_integral B (hm A),A.coupled_integral B (hm B)]
  exact A.shared_cost B

theorem charged_cost {w : ℝ} (hw : w ≤ 1) :
    (A.meet B).average (fun y ↦ w * A.residual y) + A.price B ≥ w * A.variance := by
  have he : (A.meet B).average (fun y ↦ w * A.residual y) =
      w * (A.meet B).average A.residual := by unfold average; ring
  have hp : 0 ≤ A.price B :=
    mul_nonneg (A.meet B).left.le (A.meet B).right.le
  rw [he,← (A.shared_cost B).1,mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left hp hw)

theorem residual_bounds {M y : ℝ} (ha : A.l ≤ M) (hb : A.u ≤ M)
    (hl : -A.l ≤ y) (hu : y ≤ A.u) : 0 ≤ A.residual y ∧ A.residual y ≤ M^2 := by
  have h₁ : 0 ≤ A.l+y := by linarith only [hl]
  have h₂ : 0 ≤ A.u-y := sub_nonneg.mpr hu
  have hs : 0 ≤ A.l+A.u := (add_pos A.left A.right).le
  have h : (A.l+A.u)^2 ≤ (2*M)^2 :=
    pow_le_pow_left₀ hs (by linarith only [ha,hb]) 2
  unfold residual
  exact ⟨mul_nonneg h₁ h₂,by linarith only [h,sq_nonneg (A.l+y-(A.u-y))]⟩

theorem zero_on_exit {y : ℝ} (he : y = -A.l ∨ y = A.u) : A.residual y = 0 := by
  rcases he with rfl | rfl <;> simp [residual]

theorem one_residual {p : Output} (hp : p ∈ (A.coupled B).support) :
    A.residual p.1 = 0 ∨ B.residual p.1 = 0 := by
  rcases (A.support_event B hp).1 with hl | hu
  · rcases le_total A.l B.l with h | h
    · exact .inl (A.zero_on_exit (.inl (hl.trans (congrArg Neg.neg (min_eq_left h)))))
    · exact .inr (B.zero_on_exit (.inl (hl.trans (congrArg Neg.neg (min_eq_right h)))))
  · rcases le_total A.u B.u with h | h
    · exact .inl (A.zero_on_exit (.inr (hu.trans (min_eq_left h))))
    · exact .inr (B.zero_on_exit (.inr (hu.trans (min_eq_right h))))

end Gap

/-- All entries are unconditional expectations. V i is residual budget
before launch i, including no charge for a newly drawn pair yet.
For a truncated launch law take m = E[ab 1_{a,b≤M}] and P i equal to
the probability of a fresh draw in slot i. The same price sequence C
appears in both clock ledgers. -/
theorem ledger {V C P : ℕ → ℝ} {m : ℝ} (h : ∀ i, V i + m * P i ≤ V (i+1) + C i)
    (n : ℕ) :
    V 0 + m * (∑ i ∈ range n, P i) ≤ V n + ∑ i ∈ range n, C i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add]
    linarith only [ih,h n]

/-- Every unfinished bounded launch leaves potential ≤M². At most N
skeleton launches cost at most N·R² in expectation, so the count
of observation launches is linear on the skeleton's variance scale. -/
theorem launch_bound {V W C P Q : ℕ → ℝ} {m M R : ℝ} {N n : ℕ}
    (hm : 0 < m) (hv : V 0 = 0) (hw : W 0 = 0)
    (hV : ∀ i, V i + m * P i ≤ V (i+1) + C i)
    (hW : ∀ i, W (i+1) + C i ≤ W i + R^2 * Q i)
    (ht : V n ≤ M^2) (hs : 0 ≤ W n)
    (hq : (∑ i ∈ range n, Q i) ≤ (N:ℝ)) :
    (∑ i ∈ range n, P i) ≤ (N * R^2 + M^2) / m := by
  have h₁ := ledger hV n
  have h₂ := ledger (V := fun i ↦ - W i) (C := fun i ↦ - C i) (m := -(R^2))
    (P := Q) (fun i ↦ by linarith only [hW i]) n
  rw [sum_neg_distrib] at h₂
  rw [le_div_iff₀ hm]
  linarith only [h₁,h₂,hv,hw,ht,hs,mul_le_mul_of_nonneg_left hq (sq_nonneg R)]

#print axioms Gap.conditional_cost
#print axioms Gap.shared_cost
#print axioms Gap.charged_cost
#print axioms launch_bound
end
end KiwiLean.P5a.Crossing
