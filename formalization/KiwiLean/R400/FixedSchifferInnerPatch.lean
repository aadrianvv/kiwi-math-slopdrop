import KiwiLean.R400.FixedStationarityFields
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The actual holomorphic inner Schiffer patch

In FIXED-COUNTS.md §2, a pole of order n is placed at a zero of f'
of order at least n. The product f'v then extends across the pole.
On a small closed disk around that critical point, the true patch
f+t f'v is holomorphic and introduces no 0- or 1-points for small
real t. This is the inner patch only, not straightening.
-/

namespace KiwiLean.R400.FixedSchifferInnerPatch

open Set Filter Metric Complex
open scoped Topology ComplexConjugate
open FixedStationarityFields
noncomputable section

def reflectedTerm (R : ℝ) (n : ℕ) (coeff x z : ℂ) : ℂ :=
  conj coeff*z^(n+2)/((R:ℂ)^2*((R:ℂ)^2-conj x*z)^n)

def schifferField (R : ℝ) (n : ℕ) (coeff x z : ℂ) : ℂ :=
  coeff/(z-x)^n-reflectedTerm R n coeff x z

theorem schifferField_one (R : ℝ) (coeff x z : ℂ) :
    schifferField R 1 coeff x z=poleField R coeff x z := by
  simp only [schifferField,reflectedTerm,poleField,pow_one]

theorem schifferField_two (R : ℝ) (coeff x z : ℂ) :
    schifferField R 2 coeff x z=doublePoleField R coeff x z := rfl

private theorem reflected_den_ne {R : ℝ} {x z : ℂ}
    (pos : 0<R) (xIn : ‖x‖<R) (zIn : ‖z‖<R) :
    (R:ℂ)^2-conj x*z ≠ 0 := by
  have small : ‖conj x*z‖ < R^2 := by
    rw [norm_mul,Complex.norm_conj,pow_two]
    exact mul_lt_mul_of_nonneg_of_pos xIn zIn.le (norm_nonneg _) pos
  intro e
  have n := congrArg norm (sub_eq_zero.mp e)
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos] at n
  exact small.ne' n

private theorem reflected_analytic (R : ℝ) (n : ℕ) (coeff x : ℂ)
    (pos : 0<R) (xIn : ‖x‖<R) :
    AnalyticOnNhd ℂ (reflectedTerm R n coeff x) (ball (0:ℂ) R) := by
  intro z hz
  have zIn : ‖z‖<R := by simpa only [mem_ball,dist_zero_right] using hz
  have den := mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 pos.ne'))
    (pow_ne_zero n (reflected_den_ne pos xIn zIn))
  unfold reflectedTerm
  exact (analyticAt_const.mul (analyticAt_id.pow _)).div
    (analyticAt_const.mul ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow _)) den

/-- The actual f'v, with a certified removable analytic extension at x.
The pole order may be any integer ≤ the vanishing order of f'. -/
theorem exists_holomorphic_pole_product {R : ℝ} {n : ℕ} {f : ℂ → ℂ} {x : ℂ}
    (analytic : AnalyticOnNhd ℂ f (ball (0:ℂ) R)) (xIn : x ∈ ball (0:ℂ) R)
    (order : (n:ℕ∞)≤analyticOrderAt (deriv f) x) (coeff : ℂ) :
    ∃ E : ℂ → ℂ, AnalyticOnNhd ℂ E (ball (0:ℂ) R) ∧
      ∀ z ∈ ball (0:ℂ) R, z≠x → E z=deriv f z*schifferField R n coeff x z := by
  classical
  have xR : ‖x‖<R := by simpa only [mem_ball,dist_zero_right] using xIn
  have rp : 0<R := (norm_nonneg _).trans_lt xR
  have ad : AnalyticOnNhd ℂ (deriv f) (ball (0:ℂ) R) :=
    fun z hz => (analytic z hz).deriv
  obtain ⟨G,gAt,localFactor⟩ := (natCast_le_analyticOrderAt (ad x xIn)).1 order
  let quotient : ℂ → ℂ := fun z => if z=x then G x else deriv f z/(z-x)^n
  have analyticQ : AnalyticOnNhd ℂ quotient (ball (0:ℂ) R) := by
    intro z hz
    by_cases e : z=x
    · subst z
      apply gAt.congr
      filter_upwards [localFactor] with z he
      by_cases ez : z=x
      · simp [quotient,ez]
      · rw [show quotient z=deriv f z/(z-x)^n by simp [quotient,ez],
          show deriv f z=(z-x)^n*G z from he]
        rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_ne_zero.mpr ez))]
    · have a : AnalyticAt ℂ (fun u => deriv f u/(u-x)^n) z :=
        (ad z hz).div ((analyticAt_id.sub analyticAt_const).pow _) (pow_ne_zero _ (sub_ne_zero.mpr e))
      apply a.congr
      have near : {u : ℂ | u ≠ x} ∈ nhds z := isOpen_ne.mem_nhds e
      filter_upwards [near] with u hu
      exact (show quotient u=deriv f u/(u-x)^n by simp [quotient,hu]).symm
  let E : ℂ → ℂ := fun z => coeff*quotient z-deriv f z*reflectedTerm R n coeff x z
  refine ⟨E,?_,?_ ⟩
  · intro z hz
    exact (analyticAt_const.mul (analyticQ z hz)).sub
      ((ad z hz).mul (reflected_analytic R n coeff x rp xR z hz))
  · intro z _ hz
    simp only [E,quotient,ite_eq_right hz,schifferField,mul_sub]
    ring

theorem first_order_at_critical {f : ℂ→ℂ} {x : ℂ}
    (a : AnalyticAt ℂ f x) (zero : deriv f x=0) :
    (1:ℕ∞)≤analyticOrderAt (deriv f) x := by
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n:=1) a.deriv).2 ?_
  intro i hi
  have e : i=0 := by omega
  simpa only [e,iteratedDeriv_zero] using zero

theorem second_order_at_multiple_critical {f : ℂ→ℂ} {x : ℂ}
    (a : AnalyticAt ℂ f x) (zero : deriv f x=0) (multiple : deriv (deriv f) x=0) :
    (2:ℕ∞)≤analyticOrderAt (deriv f) x := by
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n:=2) a.deriv).2 ?_
  intro i hi
  have cases : i=0 ∨ i=1 := by omega
  rcases cases with rfl | rfl
  · simpa only [iteratedDeriv_zero] using zero
  · simpa only [iteratedDeriv_one] using multiple

/-- Uniformly small real perturbations on a compact set genuinely
preserve the omission of both marks. -/
theorem omits_two_on_compact_under_small_shift {K : Set ℂ} {f E : ℂ → ℂ}
    (compact : IsCompact K) (nonempty : K.Nonempty) (fc : ContinuousOn f K)
    (ec : ContinuousOn E K) (avoid : ∀ z ∈ K, f z≠0 ∧ f z≠1) :
    ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, |t|<ε →
      ∀ z ∈ K, f z+(t:ℂ)*E z ≠ 0 ∧ f z+(t:ℂ)*E z ≠ 1 := by
  let d : ℂ → ℝ := fun z => min ‖f z‖ ‖f z-1‖
  have dc : ContinuousOn d K := fc.norm.inf' (fc.sub continuousOn_const).norm
  obtain ⟨z0,z0K,lower⟩ := compact.exists_isMinOn nonempty dc
  obtain ⟨z1,z1K,upper⟩ := compact.exists_isMaxOn nonempty ec.norm
  let δ := d z0
  let M := ‖E z1‖
  have δpos : 0<δ := lt_min (norm_pos_iff.mpr (avoid z0 z0K).1)
    (norm_pos_iff.mpr (sub_ne_zero.mpr (avoid z0 z0K).2))
  have Mnon : 0≤M := norm_nonneg _
  have mp : 0<M+1 := by linarith
  refine ⟨δ/(M+1),div_pos δpos mp,?_⟩
  intro t ht z hz
  have ltEff : ‖(t:ℂ)*E z‖<δ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h := upper hz
    change ‖E z‖≤M at h
    calc
      _ ≤ |t| *(M+1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < _ := (lt_div_iff₀ mp).1 ht
  have fLower : δ≤‖f z‖ := (lower hz).trans (min_le_left _ _)
  have diffLower : δ≤‖f z-1‖ := (lower hz).trans (min_le_right _ _)
  constructor
  · intro eq
    have fSame : f z=-((t:ℂ)*E z) := by linear_combination eq
    rw [fSame,norm_neg] at fLower
    exact (not_le_of_gt ltEff) fLower
  · intro eq
    have fSame : f z-1=-((t:ℂ)*E z) := by linear_combination eq
    rw [fSame,norm_neg] at diffLower
    exact (not_le_of_gt ltEff) diffLower

/-- A chosen smaller closed pole disk, the actual first variation
there, and a uniform interval with no new marks. -/
theorem exists_inner_schiffer_patch {R : ℝ} {n : ℕ} {f : ℂ → ℂ} {x : ℂ}
    (analytic : AnalyticOnNhd ℂ f (ball (0:ℂ) R)) (xIn : x ∈ ball (0:ℂ) R)
    (order : (n:ℕ∞)≤analyticOrderAt (deriv f) x)
    (notMark : f x≠0 ∧ f x≠1) (coeff : ℂ) :
    ∃ (E : ℂ→ℂ) (r ε : ℝ), 0<r ∧ 0<ε ∧
      closedBall x r ⊆ ball (0:ℂ) R ∧
      (∀ z ∈ ball (0:ℂ) R, z≠x → E z=deriv f z*schifferField R n coeff x z) ∧
      ∀ t : ℝ, |t|<ε →
        AnalyticOnNhd ℂ (fun z => f z+(t:ℂ)*E z) (closedBall x r) ∧
        ∀ z ∈ closedBall x r, f z+(t:ℂ)*E z≠0 ∧ f z+(t:ℂ)*E z≠1 := by
  obtain ⟨E,ae,actual⟩ := exists_holomorphic_pole_product analytic xIn order coeff
  have fcont := (analytic x xIn).continuousAt
  have z0 : ∀ᶠ z in nhds x, f z≠0 := fcont.eventually (isOpen_ne.mem_nhds notMark.1)
  have z1 : ∀ᶠ z in nhds x, f z≠1 := fcont.eventually (isOpen_ne.mem_nhds notMark.2)
  have near : {z : ℂ | z∈ball (0:ℂ) R ∧ f z≠0 ∧ f z≠1} ∈ nhds x := by
    filter_upwards [isOpen_ball.mem_nhds xIn,z0,z1] with z zi zo zn
    exact ⟨zi,zo,zn⟩
  obtain ⟨s,spos,sub⟩ := Metric.mem_nhds_iff.1 near
  let r := s/2
  have rpos : 0<r := by dsimp [r]; linarith
  have inside (z : ℂ) (hz : z∈closedBall x r) :
      z∈ball (0:ℂ) R ∧ f z≠0 ∧ f z≠1 := by
    have : z∈ball x s := by
      rw [mem_closedBall] at hz
      rw [mem_ball]
      dsimp [r] at hz
      linarith
    exact sub this
  have contained : closedBall x r⊆ball (0:ℂ) R := fun z hz => (inside z hz).1
  obtain ⟨ε,ep,staysOmitted⟩ := omits_two_on_compact_under_small_shift (isCompact_closedBall x r)
    ⟨x,mem_closedBall_self rpos.le⟩ (analytic.continuousOn.mono contained)
    (ae.continuousOn.mono contained) (fun z hz => (inside z hz).2)
  exact ⟨E,r,ε,rpos,ep,contained,actual,fun t ht =>
    ⟨fun z hz => (analytic z (contained hz)).add (analyticAt_const.mul (ae z (contained hz))),staysOmitted t ht⟩⟩

end
end KiwiLean.R400.FixedSchifferInnerPatch
