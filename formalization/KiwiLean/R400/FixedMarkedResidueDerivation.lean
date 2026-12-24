import KiwiLean.R400.FixedMajorantFromMarked
import KiwiLean.R400.FixedUnivalentResidues
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signed residues of the same logarithm used by the majorant

The actual analytic mark factors show that, after cancelling the
poles, factorization (5) becomes an equality between analytic
functions. Equality on the comparison circle implies equality
throughout the disk by the identity theorem. Evaluating and
differentiating at the marks then yields their actual signed
residues, with no supplied residue relations.
-/

namespace KiwiLean.R400.FixedMarkedResidueDerivation

open Set Filter Metric Complex
open scoped Topology
open FixedMarkedFactorization FixedMajorantFromBoundary FixedUnivalentResidues
noncomputable section

structure SignedResidues (critical : Bool) (L : ℂ → ℂ) (a b c x : ℂ) : Prop where
  atA : criticalFactor critical x a * Complex.exp (L a) = -((a-b)*(a-c))
  atB : criticalFactor critical x b * Complex.exp (L b) = (b-a)*(b-c)
  atC : criticalFactor critical x c * Complex.exp (L c) = (c-a)*(c-b)

/-- The ordinary signed residues used in the no-critical §5 proof. -/
theorem SignedResidues.to_univalent {L : ℂ → ℂ} {a b c x : ℂ}
    (s : SignedResidues false L a b c x) : Residues L a b c := by
  exact ⟨by simpa only [criticalFactor, Bool.false_eq_true, ite_false,one_mul] using s.atA,
    by simpa only [criticalFactor, Bool.false_eq_true, ite_false,one_mul] using s.atB,
    by simpa only [criticalFactor, Bool.false_eq_true, ite_false,one_mul] using s.atC⟩

private def circleArc (t : ℝ) : ℂ := 23*Complex.exp ((t:ℂ)*Complex.I)

private theorem circleArc_norm (t : ℝ) : ‖circleArc t‖=23 := by
  rw [circleArc,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  norm_num

private theorem circleArc_im_pos {t : ℝ} (ht : 0<t) (pi : t<Real.pi) :
    0<(circleArc t).im := by
  have re23 : (23:ℂ).re=23 := by norm_num
  have im23 : (23:ℂ).im=0 := by norm_num
  rw [circleArc,Complex.mul_im,Complex.exp_im]
  simp only [re23,im23,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_im,Complex.I_re,zero_mul,mul_one,add_zero]
  exact mul_pos (by norm_num) (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ht pi))

private theorem circle_accumulates {A B : ℂ → ℂ}
    (agree : ∀ z : ℂ, ‖z‖=23 → A z=B z) :
    (23:ℂ) ∈ closure {z : ℂ | A z=B z ∧ z ≠ (23:ℂ)} := by
  have cont : Continuous circleArc := by unfold circleArc; fun_prop
  have start : circleArc 0=(23:ℂ) := by simp [circleArc]
  rw [mem_closure_iff_nhds]
  intro U hU
  have near : ∀ᶠ t : ℝ in nhds (0:ℝ), circleArc t∈U := by
    rw [← start] at hU
    exact cont.continuousAt hU
  have nearPi : ∀ᶠ t : ℝ in nhds (0:ℝ), t<Real.pi :=
    isOpen_Iio.mem_nhds Real.pi_pos
  have all : ∀ᶠ t : ℝ in nhdsWithin (0:ℝ) (Ioi 0),
      circleArc t∈U ∧ 0<t ∧ t<Real.pi := by
    filter_upwards [near.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin,
      nearPi.filter_mono nhdsWithin_le_nhds] with t hu ht hi
    exact ⟨hu,ht,hi⟩
  obtain ⟨t,hU',ht,hi⟩ := all.exists
  refine ⟨circleArc t,hU',agree _ (circleArc_norm t),?_⟩
  intro e
  have im := circleArc_im_pos ht hi
  rw [e] at im
  norm_num at im

private theorem deriv_of_simple_factor {f G : ℂ → ℂ} {D : Set ℂ} {u k : ℂ}
    (openD : IsOpen D) (uIn : u ∈ D) (aG : AnalyticAt ℂ G u)
    (eq : ∀ z ∈ D, f z=(z-u)*G z+k) :
    deriv f u=G u := by
  have ev : f =ᶠ[nhds u] (fun z => (z-u)*G z+k) :=
    Filter.eventually_of_mem (openD.mem_nhds uIn) (fun z hz => eq z hz)
  have d := (((hasDerivAt_id u).sub_const u).mul aG.differentiableAt.hasDerivAt).add_const k
  change HasDerivAt (fun z : ℂ => (z-u)*G z+k)
    (1*G u+(u-u)*deriv G u) u at d
  rw [ev.deriv_eq]
  simpa only [one_mul,sub_self,zero_mul,add_zero] using d.deriv

theorem signed_residues_of_boundary_factorization {R : ℝ} {f L : ℂ → ℂ}
    {a b c x : ℂ} {critical : Bool}
    (marks : MarkedData R f a b c) (la : AnalyticOnNhd ℂ L (ball (0:ℂ) R))
    (eq5 : ∀ z : ℂ, ‖z‖=23 → markedM f z = logarithmicBoundaryFactor critical L a b c x z) :
    SignedResidues critical L a b c x := by
  obtain ⟨U,V,uv⟩ := exists_separated_mark_factors marks
  let fac : ℂ → ℂ := fun z => criticalFactor critical x z*Complex.exp (L z)
  let C : ℂ → ℂ := fun z => fac z*(U z*V z)
  have fa : AnalyticOnNhd ℂ fac (ball (0:ℂ) R) := by
    intro z hz
    have d : AnalyticAt ℂ (criticalFactor critical x) z := by
      cases critical
      · exact analyticAt_const
      · exact analyticAt_id.sub analyticAt_const
    exact d.mul (la z hz).cexp
  have aC : AnalyticOnNhd ℂ C (ball (0:ℂ) R) :=
    fun z hz => (fa z hz).mul ((uv.UAnalytic z hz).mul (uv.VAnalytic z hz))
  have ad : AnalyticOnNhd ℂ (deriv f) (ball (0:ℂ) R) :=
    fun z hz => (marks.analytic z hz).deriv
  have agrees (z : ℂ) (circle : ‖z‖=23) : C z=deriv f z := by
    have zIn : z ∈ ball (0:ℂ) R := by
      rw [mem_ball,dist_zero_right,circle]
      linarith [marks.radius]
    have separate {m : ℂ} (hm : ‖m‖≤1) : z≠m := by
      intro e
      rw [e] at circle
      linarith
    have za := separate marks.markA
    have zb := separate marks.markB
    have zc := separate marks.markC
    have pn : markProduct a b c z ≠ 0 := mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr za) (sub_ne_zero.mpr zb)) (sub_ne_zero.mpr zc)
    have fz : f z≠0 := fun e => za ((marks.zeros z zIn).1 e)
    have fo : f z≠1 := fun e => ((marks.ones z zIn).1 e).elim zb zc
    have exactEq := eq5 z circle
    rw [markedM_eq_logarithmic_quotient (marks.analytic z zIn).differentiableAt fz fo] at exactEq
    change deriv f z/(f z*(f z-1))=fac z/markProduct a b c z at exactEq
    have den : f z*(f z-1)=markProduct a b c z*(U z*V z) := by
      rw [uv.atOne z zIn,uv.atZero z zIn]
      unfold markProduct
      ring
    calc
      C z = (fac z/markProduct a b c z)*(f z*(f z-1)) := by
        unfold C
        rw [den,← mul_assoc (fac z/markProduct a b c z) (markProduct a b c z) (U z*V z),
          div_mul_cancel₀ _ pn]
      _ = _ := by rw [← exactEq,div_mul_cancel₀ _ (mul_ne_zero fz (sub_ne_zero.mpr fo))]
  have base : (23:ℂ) ∈ ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right]
    norm_num
    linarith [marks.radius]
  have full := aC.eqOn_of_preconnected_of_mem_closure ad (convex_ball (0:ℂ) R).isPreconnected
    base (circle_accumulates agrees)
  have markInside {m : ℂ} (hm : ‖m‖≤1) : m ∈ ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right]
    linarith [marks.radius]
  have ain := markInside marks.markA
  have bin := markInside marks.markB
  have cin := markInside marks.markC
  have zA : f a=0 := (marks.zeros a ain).2 rfl
  have oB : f b=1 := (marks.ones b bin).2 (Or.inl rfl)
  have oC : f c=1 := (marks.ones c cin).2 (Or.inr rfl)
  have derA : deriv f a=U a := deriv_of_simple_factor (k:=0) isOpen_ball ain (uv.UAnalytic a ain)
    (fun z hz => by simpa only [add_zero] using uv.atZero z hz)
  have derB : deriv f b=(b-c)*V b := by
    apply deriv_of_simple_factor (G:=fun z => (z-c)*V z) (k:=1) isOpen_ball bin
      ((analyticAt_id.sub analyticAt_const).mul (uv.VAnalytic b bin))
    intro z hz
    have e := uv.atOne z hz
    rw [mul_assoc] at e
    linear_combination e
  have derC : deriv f c=(c-b)*V c := by
    apply deriv_of_simple_factor (G:=fun z => (z-b)*V z) (k:=1) isOpen_ball cin
      ((analyticAt_id.sub analyticAt_const).mul (uv.VAnalytic c cin))
    intro z hz
    have e := uv.atOne z hz
    rw [mul_comm (z-b) (z-c),mul_assoc] at e
    linear_combination e
  refine ⟨?_,?_,?_⟩
  · have known := full ain
    change fac a*(U a*V a)=deriv f a at known
    rw [derA] at known
    have residual : ((a-b)*(a-c))*V a=(-1:ℂ) := by
      have e := uv.atOne a ain
      rw [zA,zero_sub] at e
      exact e.symm
    have cancelled : fac a*V a=1 := by
      apply mul_right_cancel₀ (uv.UNotZero a ain)
      linear_combination known
    change fac a=-((a-b)*(a-c))
    apply mul_right_cancel₀ (uv.VNotZero a ain)
    rw [cancelled,neg_mul,residual,neg_neg]
  · have known := full bin
    change fac b*(U b*V b)=deriv f b at known
    rw [derB] at known
    have cancelled : fac b*U b=b-c := by
      apply mul_right_cancel₀ (uv.VNotZero b bin)
      linear_combination known
    have residual := (uv.atZero b bin).symm
    rw [oB] at residual
    change fac b=(b-a)*(b-c)
    apply mul_right_cancel₀ (uv.UNotZero b bin)
    rw [cancelled,mul_assoc,mul_comm (b-c) (U b),← mul_assoc,residual,one_mul]
  · have known := full cin
    change fac c*(U c*V c)=deriv f c at known
    rw [derC] at known
    have cancelled : fac c*U c=c-b := by
      apply mul_right_cancel₀ (uv.VNotZero c cin)
      linear_combination known
    have residual := (uv.atZero c cin).symm
    rw [oC] at residual
    change fac c=(c-a)*(c-b)
    apply mul_right_cancel₀ (uv.UNotZero c cin)
    rw [cancelled,mul_assoc,mul_comm (c-b) (U c),← mul_assoc,residual,one_mul]

end
end KiwiLean.R400.FixedMarkedResidueDerivation
