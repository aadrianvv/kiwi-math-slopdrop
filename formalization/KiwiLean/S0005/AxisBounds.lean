import KiwiLean.S0005.AxisNorms

/-! S0005. Frequency-independent majorants for the scalar problem. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open MeasureTheory Mode
set_option autoImplicit false

theorem order_pos (i : Mode) : 0 < order i := by unfold order; positivity

theorem grad_le (i j : Mode) (u w : ℂ) :
    ‖grad i j u w‖ ≤ order i * order j * ‖u‖ + |(i.k:ℝ)| * |(j.k:ℝ)| * ‖w‖ := by
  refine (norm_sub_le ..).trans_eq ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (order_pos _)
    (order_pos _)),Complex.norm_real,Real.norm_eq_abs,abs_mul]

theorem mixed_le (i j : Mode) {u w : ℂ} {c : ℝ} (hu : ‖u‖ ≤ c) (hw : ‖w‖ ≤ c) :
    ‖mixed i j u w‖ ≤ cap i.p j.p * c * i.scale := by
  have p := mul_pos (order_pos i) (order_pos j)
  have x := one_le_mul_of_one_le_of_one_le i.one_le_scale j.one_le_scale
  rw [mixed,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos j.scale_pos,
    div_le_iff₀ j.scale_pos]
  refine (grad_le ..).trans ?_
  have a := (mul_le_mul_of_nonneg_left hu p.le).trans (le_mul_of_one_le_right
    (mul_nonneg p.le ((norm_nonneg _).trans hu)) x)
  have b := mul_le_mul (mul_le_mul i.abs_le_scale j.abs_le_scale (abs_nonneg _)
    i.scale_pos.le) hw (norm_nonneg _) (mul_pos i.scale_pos j.scale_pos).le
  refine (add_le_add a b).trans_eq ?_
  unfold cap order
  ring

theorem link_le (i j : Mode) {u w : ℂ} {c : ℝ} (hu : ‖u‖ ≤ c) (hw : ‖w‖ ≤ c) :
    ‖link i j u w‖ ≤ cap i.p j.p * c := by
  rw [link,mul_comm (i.scale:ℂ),←div_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos i.scale_pos,div_le_iff₀ i.scale_pos]
  exact mixed_le i j hu hw

def radCoeff (d m : ℕ) := (2*m+2:ℝ) * (2*m+d) / 2

theorem lap_zero (d m : ℕ) (u v w : ℂ) :
    lap d (radial m) u v w = radCoeff d m * u := by
  simp [lap,radial,order,radCoeff]
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Data
variable (o : Data Ω) (μ : Measure Ω) (d : ℕ)

def baseCost (p : ℕ) := cap p p * o.moment μ (p+p+1)
def firstCost (m p : ℕ) := o.moment μ (m+m) + o.baseCost μ p
def cost (m p q : ℕ) :=
  cap m p * o.firstCost μ (m+p+1) q +
  cap m q * o.firstCost μ (m+q+1) p +
  cap p q * o.moment μ ((m+1)+(p+q+1))
def diagCost : ℕ → ℕ → ℝ
  | 0, p => o.baseCost μ p
  | m+1, p => |radCoeff d m| * diagCost m p + o.cost μ m p p
def secondCost (m p q : ℕ) := o.diagCost μ d m p + o.diagCost μ d m q
def wideCost (m p q : ℕ) := o.cost μ m p q +
  (m+p+q+3 : ℝ) * o.secondCost μ d (m+1) p q
def termCost (p q r s : ℕ) := cap p r * o.secondCost μ d (p+r+1) q s
def pairCost (p q r s : ℕ) :=
  o.termCost μ d p q r s + o.termCost μ d p q s r +
  o.termCost μ d q p r s + o.termCost μ d q p s r

end Data

namespace Moments
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {o : Data Ω} {d : ℕ}
    (h : Moments μ o d)

private theorem shrink {x z : ℂ} (hx : 1 ≤ x.re) : ‖z‖ ≤ ‖x*z‖ := by
  rw [norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (hx.trans (Complex.re_le_norm x))

include h

theorem diag0 (i : Mode) : o.diag μ d 0 i ≤ o.baseCost μ i.p := by
  rw [h.diag_eq]
  change ‖o.second μ d .one unit i i.bar‖ ≤ _
  refine (shrink (x := (i.p + i.bar.p + 2 : ℂ)) (by simp; linarith)).trans ?_
  rw [h.base]
  exact link_le _ _ (h.mean_le ..) (h.mean_le ..)

theorem first_bound (t : Test) (a i : Mode) : ‖o.first μ d t a i‖ ≤ o.firstCost μ a.p i.p :=
  (h.first_le t a i).trans (add_le_add le_rfl (h.diag0 i))

theorem two_bound (a i j : Mode) :
    ‖(a.p + i.p + j.p + 3 : ℂ) * o.second μ d .one a.up i j -
      lap d a (o.second μ d .one a i j) (o.second μ d .axis a i j)
        (o.second μ d .belt a i j)‖ ≤ o.cost μ a.p i.p j.p * a.scale := by
  rw [h.two,show ∀ x y z w : ℂ, x + y + z + w - x = y + z + w by intros; abel,
      Data.cost,add_mul,add_mul]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add
    (mixed_le _ _ (h.first_bound ..) (h.first_bound ..))
    (mixed_le _ _ (h.first_bound ..) (h.first_bound ..)))) ?_)
  refine (link_le _ _ (h.mean_le ..) (h.mean_le ..)).trans
    (le_mul_of_one_le_right ?_ a.one_le_scale)
  exact mul_nonneg (cap_pos ..).le (h.moment_nonneg _)

theorem diagonal_le (m : ℕ) (i : Mode) : o.diag μ d m i ≤ o.diagCost μ d m i.p := by
  induction m with
  | zero => exact h.diag0 _
  | succ m ih =>
    rw [Data.diagCost,h.diag_eq]
    change ‖o.second μ d .one (radial m).up i i.bar‖ ≤ _
    refine (shrink (x := (m + i.p + i.bar.p + 3 : ℂ)) (by simp; linarith)).trans ?_
    have b := h.two_bound (radial m) i i.bar
    rw [show (radial m).scale = 1 by simp [scale,radial],mul_one,lap_zero] at b
    have e := sub_le_iff_le_add'.mp ((norm_sub_norm_le ..).trans b)
    refine e.trans (add_le_add ?_ le_rfl)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,←h.diag_eq]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)

theorem second_bound (t : Test) (a i j : Mode) :
    ‖o.second μ d t a i j‖ ≤ o.secondCost μ d a.p i.p j.p :=
  (h.second_le ..).trans (add_le_add (h.diagonal_le _ i) (h.diagonal_le _ j))

theorem wide_bound (a i j : Mode) :
    ‖lap d a (o.second μ d .one a i j) (o.second μ d .axis a i j)
      (o.second μ d .belt a i j)‖ ≤ o.wideCost μ d a.p i.p j.p * a.scale := by
  have n : ‖(a.p+i.p+j.p+3:ℂ)‖ = (a.p+i.p+j.p+3:ℝ) := by
    rw [←show ((a.p+i.p+j.p+3:ℝ):ℂ) = a.p+i.p+j.p+3 by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have b := h.two_bound a i j
  rw [norm_sub_rev] at b
  have e := sub_le_iff_le_add.mp ((norm_sub_norm_le ..).trans b)
  rw [norm_mul,n] at e
  rw [Data.wideCost,add_mul]
  refine e.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (h.second_bound ..) (by positivity)).trans ?_
  exact le_mul_of_one_le_right
    (mul_nonneg (by positivity) ((norm_nonneg _).trans (h.second_bound .one a.up i j))) a.one_le_scale

theorem term_bound (i j k l : Mode) :
    ‖o.linkTerm μ d i j k l‖ ≤ o.termCost μ d i.p j.p k.p l.p :=
  link_le _ _ (h.second_bound ..) (h.second_bound ..)

theorem pair_bound (i j k l : Mode) :
    ‖o.pair μ d i j k l‖ ≤ o.pairCost μ d i.p j.p k.p l.p := by
  refine (shrink (x := (i.p+j.p+k.p+l.p+4:ℂ)) (by simp; linarith)).trans ?_
  rw [h.four]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add (h.term_bound ..) (h.term_bound ..)))
      (h.term_bound ..)))
    (h.term_bound ..))

end Moments
#print axioms Moments.pair_bound
#print axioms Moments.wide_bound
end KiwiLean.S0005.Axis
