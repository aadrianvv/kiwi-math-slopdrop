import KiwiLean.R406.Twins
import Mathlib.Analysis.Complex.AbsMax

/-! Continuation of identities for real parts. In the central sector,
the fold has positive logarithmic growth at the origin of the strip.
The opposite determination is parametrized by the lower half of a
narrower strip, shifted up by π. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

def lower (a : ℝ) : Set ℂ := strip a ∩ {z | z.im < 0}

lemma lower_open (a : ℝ) : IsOpen (lower a) :=
  (strip_open a).inter (isOpen_lt Complex.continuous_im continuous_const)

lemma lower_convex (a : ℝ) : Convex ℝ (lower a) := by
  apply (strip_convex a).inter
  intro z hz w hw x y xp yp e
  change (x • z + y • w).im < 0
  rw [Complex.add_im,Complex.smul_im,Complex.smul_im]
  exact convex_Iio (0:ℝ) hz hw xp yp e

lemma lower_into {a : ℝ} (p : OpenGap a) {z : ℂ} (hz : z ∈ lower a) :
    slide π z ∈ strip π := by
  have H := abs_lt.mp (show |z.im| < a from hz.1)
  have L : z.im < 0 := hz.2
  change |(slide π z).im| < π
  rw [slide_im,abs_lt]
  constructor <;> linarith [p.hi,pi_pos]

lemma const_of_real {P : ℂ → ℂ} {E : Set ℂ} (o : IsOpen E) (c : Convex ℝ E)
    (diff : DifferentiableOn ℂ P E) {z : ℂ} (hz : z ∈ E)
    (real : ∀ᶠ w in 𝓝 z, (P w).re = 0) : ∀ w ∈ E, P w = P z := by
  let G (w : ℂ) := P w - P z + 1
  have one : G z = 1 := by simp [G]
  have Hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ G w :=
    (o.eventually_mem hz).mono fun w hw =>
      ((diff.differentiableAt (o.mem_nhds hw)).sub_const _).add_const _
  have Mn : IsLocalMin (norm ∘ G) z := by
    filter_upwards [real] with w hw
    simp only [Function.comp_apply,one,norm_one]
    apply le_trans _ (Complex.re_le_norm (G w))
    simp [G,hw,real.self_of_nhds]
  have H := (Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm Hd Mn).resolve_right
    (by rw [one];exact one_ne_zero)
  have B : P =ᶠ[𝓝 z] fun _ => P z := by
    filter_upwards [H] with w e
    simpa [G,sub_eq_zero] using e
  have C := (diff.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const c.isPreconnected hz B
  exact fun _ hw => C hw

structure Join (a d : ℝ) (P Q : ℂ → ℂ) : Prop where
  angle : OpenGap a
  degree : 0 < d
  first : Shape P
  second : Shape Q
  norm : (P 0).re = 1
  center : ∀ z ∈ strip (gap a), (P z).re ≠ 0 →
    (twins Q a z).re = d * max (P z).re 0
  other : ∀ z ∈ lower a, (P (slide π z)).re ≠ 0 →
    (twins Q (gap a) z).re = d * max (P (slide π z)).re 0

namespace Join
variable {a d : ℝ} {P Q : ℂ → ℂ} (J : Join a d P Q)
include J

lemma central :
    ∀ z ∈ strip (gap a), (twins Q a z).re = d * (P z).re := by
  have p := J.angle
  let G := fun z => twins Q a z - d*P z
  have D : DifferentiableOn ℂ G (strip (gap a)) :=
    (J.second.twin_diff p.pos.le (by unfold gap;ring)).sub
      (differentiableOn_const _ |>.mul (J.first.diff.mono (strip_mono p.gap_lt.le)))
  have zero : (0:ℂ) ∈ strip (gap a) := by simp [strip,p.gap_pos]
  have E : ∀ᶠ z in 𝓝 (0:ℂ), (G z).re = 0 := by
    have cp := Complex.continuous_re.continuousAt.comp (J.first.diff.continuousOn.continuousAt ((strip_open π).mem_nhds
      (show (0:ℂ) ∈ strip π by simp [strip,pi_pos])))
    have T := cp.eventually (lt_mem_nhds (show 0 < (P 0).re by rw [J.norm];exact one_pos))
    filter_upwards [(strip_open _).eventually_mem zero,T] with z hz hp
    change 0 < (P z).re at hp
    simp only [G,Complex.sub_re,Complex.re_ofReal_mul,J.center z hz (ne_of_gt hp),
      max_eq_left (le_of_lt hp),sub_self]
  intro z hz
  have eq := const_of_real (strip_open _) (strip_convex _) D zero E z hz
  have e := (congrArg Complex.re eq).trans E.self_of_nhds
  unfold G at e
  rwa [Complex.sub_re,Complex.re_ofReal_mul,sub_eq_zero] at e

lemma nonneg {z : ℂ} (hz : z ∈ strip (gap a)) : 0 ≤ (P z).re := by
  by_contra! h
  have e := J.center z hz h.ne
  rw [J.central z hz,max_eq_right h.le,mul_zero] at e
  exact (mul_ne_zero J.degree.ne' h.ne) e

lemma exterior_diff :
    DifferentiableOn ℂ (twins Q (gap a)) (strip a) :=
  J.second.twin_diff J.angle.gap_pos.le (by unfold gap;ring)

end Join
end Scaling
end KiwiLean.R406
