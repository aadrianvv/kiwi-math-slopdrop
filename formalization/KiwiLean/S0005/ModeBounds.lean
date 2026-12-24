import KiwiLean.S0005.ModeNorms

/-! S0005. Frequency-independent majorants for the compensated moments. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Mode
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Observations
variable (o : Observations Ω) (μ : Measure Ω)

def baseCost (p : ℕ) := cap p p * o.radialMoment μ (p+p+1)
def firstCost (m p : ℕ) := o.radialMoment μ (m+m) + o.baseCost μ p
def cost (m p q : ℕ) :=
  cap m p * o.firstCost μ (m+p+1) q +
  cap m q * o.firstCost μ (m+q+1) p +
  cap p q * o.radialMoment μ ((m+1)+(p+q+1))
def diagCost : ℕ → ℕ → ℝ
  | 0, p => o.baseCost μ p
  | m+1, p => |(radial m).lap| * diagCost m p + o.cost μ m p p
def secondCost (m p q : ℕ) := o.diagCost μ m p + o.diagCost μ m q
def wideCost (m p q : ℕ) := o.cost μ m p q +
  (m+p+q+3 : ℝ) * o.secondCost μ (m+1) p q
def termCost (p q r s : ℕ) := cap p r * o.secondCost μ (p+r+1) q s
def pairCost (p q r s : ℕ) :=
  o.termCost μ p q r s + o.termCost μ p q s r +
  o.termCost μ q p r s + o.termCost μ q p s r

end Observations

namespace DynkinMoments
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {o : Observations Ω}
    (h : DynkinMoments μ o)

private theorem shrink {x z : ℂ} (hx : 1 ≤ x.re) : ‖z‖ ≤ ‖x*z‖ := by
  rw [norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (hx.trans (Complex.re_le_norm x))

include h

omit [IsProbabilityMeasure μ] in
theorem diag0 (i : Mode) : o.diagonal μ 0 i ≤ o.baseCost μ i.p := by
  rw [h.toRegular.diagonal_eq]
  change ‖o.second μ unit i i.bar‖ ≤ _
  refine (shrink (x := (i.p + i.bar.p + 2 : ℂ)) (by simp; linarith)).trans ?_
  rw [h.base,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (i.link_le _) (h.toRegular.mean_le _) (norm_nonneg _) (cap_pos ..).le

theorem first_bound (a i : Mode) : ‖o.first μ a i‖ ≤ o.firstCost μ a.p i.p :=
  (h.toRegular.first_le a i).trans (add_le_add le_rfl (h.diag0 i))

theorem two_bound (a i j : Mode) :
    ‖(a.p + i.p + j.p + 3 : ℂ) * o.second μ a.up i j -
      (a.lap:ℂ) * o.second μ a i j‖ ≤ o.cost μ a.p i.p j.p * a.scale := by
  have one (i j : Mode) : ‖(a.mixed i:ℂ) * o.first μ (a.join i) j‖ ≤
      (cap a.p i.p * o.firstCost μ (a.p+i.p+1) j.p) * a.scale := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_right_comm]
    exact mul_le_mul (a.mixed_le i) (h.first_bound _ j) (norm_nonneg _) (by
      exact mul_nonneg (cap_pos ..).le a.scale_pos.le)
  rw [h.two,show ∀ x y z w : ℂ, x + y + z + w - x = y + z + w by intros; abel,
      Observations.cost,add_mul,add_mul]
  refine (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add (one i j) (one j i))) ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (i.link_le j) (h.toRegular.mean_le _) (norm_nonneg _)
    (cap_pos ..).le).trans (le_mul_of_one_le_right ?_ a.one_le_scale)
  exact mul_nonneg (cap_pos ..).le (Observations.radialMoment_nonneg _)

theorem diagonal_le (m : ℕ) (i : Mode) : o.diagonal μ m i ≤ o.diagCost μ m i.p := by
  induction m with
  | zero => exact h.diag0 _
  | succ m ih =>
    rw [Observations.diagCost,h.toRegular.diagonal_eq]
    change ‖o.second μ (radial m).up i i.bar‖ ≤ _
    refine (shrink (x := (m + i.p + i.bar.p + 3 : ℂ)) (by simp; linarith)).trans ?_
    have b := h.two_bound (radial m) i i.bar
    rw [show (radial m).scale = 1 by simp [scale,radial],mul_one] at b
    have d := sub_le_iff_le_add'.mp ((norm_sub_norm_le ..).trans b)
    refine d.trans (add_le_add ?_ le_rfl)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,←h.toRegular.diagonal_eq]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)

theorem second_bound (a i j : Mode) :
    ‖o.second μ a i j‖ ≤ o.secondCost μ a.p i.p j.p :=
  (h.toRegular.second_le ..).trans (add_le_add (h.diagonal_le _ i) (h.diagonal_le _ j))

theorem wide_bound (a i j : Mode) :
    |a.lap| * ‖o.second μ a i j‖ ≤ o.wideCost μ a.p i.p j.p * a.scale := by
  have n : ‖(a.p+i.p+j.p+3:ℂ)‖ = (a.p+i.p+j.p+3:ℝ) := by
    rw [←show ((a.p+i.p+j.p+3:ℝ):ℂ) = a.p+i.p+j.p+3 by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have b := h.two_bound a i j
  rw [norm_sub_rev] at b
  have d := sub_le_iff_le_add.mp ((norm_sub_norm_le ..).trans b)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,n] at d
  rw [Observations.wideCost,add_mul]
  refine d.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (h.second_bound ..) (by positivity)).trans ?_
  exact le_mul_of_one_le_right
    (mul_nonneg (by positivity) ((norm_nonneg _).trans (h.second_bound ..))) a.one_le_scale

theorem term_bound (i j k l : Mode) :
    ‖o.linkTerm μ i j k l‖ ≤ o.termCost μ i.p j.p k.p l.p := by
  rw [Observations.linkTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (i.link_le k) (h.second_bound ..) (norm_nonneg _) (cap_pos ..).le

theorem pair_bound (i j k l : Mode) :
    ‖o.pair μ i j k l‖ ≤ o.pairCost μ i.p j.p k.p l.p := by
  refine (shrink (x := (i.p+j.p+k.p+l.p+4:ℂ)) (by simp; linarith)).trans ?_
  rw [h.four]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add (h.term_bound ..) (h.term_bound ..)))
      (h.term_bound ..)))
    (h.term_bound ..))

end DynkinMoments
#print axioms DynkinMoments.pair_bound
#print axioms DynkinMoments.wide_bound
end KiwiLean.S0005
