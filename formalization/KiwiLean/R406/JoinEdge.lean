import KiwiLean.R406.JoinShape
import KiwiLean.R406.PureShape

/-! When a negative value occurs beyond the central sector, analytic
continuation forces both real parts to vanish along its edges. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

lemma slide_back (a : ℝ) (z : ℂ) : slide a (slide (-a) z) = z := by simp [slide]

lemma outer_point {a : ℝ} {w : ℂ} (lo : gap a < w.im) (hi : w.im < π) :
    slide (-π) w ∈ lower a := by
  unfold gap at lo
  change |(slide (-π) w).im| < a ∧ (slide (-π) w).im < 0
  rw [slide_im,abs_lt]
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

lemma shape_line {P : ℂ → ℂ} (S : Shape P) (x : ℝ) {a : ℝ} (h : |a| < π) :
    ContinuousAt (fun t => (P (slide t x)).re) a := by
  have K : slide a x ∈ strip π := by simpa [strip,slide_im] using h
  have T : Continuous (fun t => slide t x) := by unfold slide;fun_prop
  exact Complex.continuous_re.continuousAt.comp ((S.diff.continuousOn.continuousAt ((strip_open π).mem_nhds K)).comp
    (f := fun t => slide t x) T.continuousAt)

namespace Join
variable {a d : ℝ} {P Q : ℂ → ℂ} (J : Join a d P Q)
include J

lemma nonneg_line (x : ℝ) : 0 ≤ (P (slide (gap a) x)).re := by
  have h := J.angle.gap_pos
  have D := shape_line J.first x (show |gap a| < π by
    rw [abs_of_pos h];exact J.angle.gap_lt)
  apply ge_of_tendsto (D.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (gap a))))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with t ht tp
  apply J.nonneg
  change |(slide t x).im| < gap a
  rw [slide_im,Complex.ofReal_im,zero_add,abs_of_pos tp]
  exact ht

lemma exterior_eq_zero {z : ℂ} (hz : z ∈ lower a) (neg : (P (slide π z)).re < 0) :
    ∀ w ∈ strip a, (twins Q (gap a) w).re = 0 := by
  have C := J.first.diff.continuousOn.continuousAt
    ((strip_open π).mem_nhds (lower_into J.angle hz))
  have L := (Complex.continuous_re.continuousAt.comp (C.comp (slide_cont π).continuousAt)).eventually (gt_mem_nhds neg)
  have E : ∀ᶠ w in 𝓝 z, (twins Q (gap a) w).re = 0 := by
    filter_upwards [(lower_open _).eventually_mem hz,L] with w hw nw
    change (P (slide π w)).re < 0 at nw
    rw [J.other w hw (ne_of_lt nw),max_eq_right (le_of_lt nw),mul_zero]
  have H := const_of_real (strip_open _) (strip_convex _) J.exterior_diff hz.1 E
  exact fun w hw => (congrArg Complex.re (H w hw)).trans E.self_of_nhds

lemma vanishing {z : ℂ} (hz : z ∈ lower a) (neg : (P (slide π z)).re < 0) :
    (∀ x : ℝ, (P (slide (gap a) x)).re = 0) ∧ (∀ x : ℝ, (Q (slide (gap a) x)).re = 0) := by
  have H := J.exterior_eq_zero hz neg
  have h := J.angle.gap_pos
  constructor
  · intro x
    refine le_antisymm ?_ (J.nonneg_line x)
    have D := shape_line J.first x (show |gap a| < π by
      rw [abs_of_pos h];exact J.angle.gap_lt)
    apply le_of_tendsto (D.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (gap a))))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds J.angle.gap_lt)] with t ht tp
    have e : (slide t x).im = t := by rw [slide_im,Complex.ofReal_im,zero_add]
    have K := outer_point (a := a) (w := slide t x) (by rwa [e]) (by rwa [e])
    change (P (slide t x)).re ≤ 0
    by_contra! h
    have L := J.other _ K (by rw [slide_back]; exact ne_of_gt h)
    rw [slide_back,H _ K.1,max_eq_left (le_of_lt h)] at L
    exact (mul_pos J.degree h).ne L
  · intro x
    have L := H x (by simp [strip,J.angle.pos])
    rw [J.second.twin_re] at L
    linarith

end Join
end Scaling
end KiwiLean.R406
