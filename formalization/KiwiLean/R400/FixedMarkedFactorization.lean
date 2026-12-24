import KiwiLean.R400.FixedSimpleFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual marked factors in the distinct fixed-count case

FIXED-COUNTS.md §1 and §3, source lines 22–27, (5) lines 79–85.
With one simple zero a, two distinct simple 1-points b,c, and the
critical-set alternative from §2, divide out these actual factors.
The remaining holomorphic quotient is everywhere nonzero and hence
has a disk logarithm. No residues or analytic factorization are
supplied to obtain (5).
-/

namespace KiwiLean.R400.FixedMarkedFactorization

open Set Metric Complex
open FixedSimpleFactor
noncomputable section

structure MarkedData (R : ℝ) (f : ℂ → ℂ) (a b c : ℂ) : Prop where
  radius : 39 < R
  analytic : AnalyticOnNhd ℂ f (ball (0:ℂ) R)
  markA : ‖a‖ ≤ 1
  markB : ‖b‖ ≤ 1
  markC : ‖c‖ ≤ 1
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  zeros : ∀ z ∈ ball (0:ℂ) R, f z=0 ↔ z=a
  ones : ∀ z ∈ ball (0:ℂ) R, f z=1 ↔ z=b ∨ z=c
  simpleA : deriv f a ≠ 0
  simpleB : deriv f b ≠ 0
  simpleC : deriv f c ≠ 0

/-- The exact §2 critical-set alternative; in the locally univalent
case the dummy x is unrestricted. -/
structure CriticalData (critical : Bool) (R : ℝ) (f : ℂ → ℂ) (x : ℂ) : Prop where
  small : critical = true → ‖x‖ ≤ 2
  zeros : ∀ z ∈ ball (0:ℂ) R, deriv f z=0 ↔ critical=true ∧ z=x
  simple : critical = true → deriv (deriv f) x ≠ 0

def transformedF (f : ℂ → ℂ) (z : ℂ) : ℂ := (f z-1)/f z

def markedM (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (transformedF f) z / transformedF f z

def markedPolynomial (a b c z : ℂ) : ℂ := (z-a)*(z-b)*(z-c)

private theorem norm_small_in_ball {R : ℝ} {z : ℂ} (Rlarge : 39 < R) (small : ‖z‖≤2) :
    z ∈ ball (0:ℂ) R := by
  rw [mem_ball, dist_zero_right]
  linarith

theorem radius23_is_inside {R : ℝ} (Rlarge : 39 < R) :
    closedBall (0:ℂ) 23 ⊆ ball (0:ℂ) R := by
  intro z hz
  rw [mem_closedBall, dist_zero_right] at hz
  rw [mem_ball, dist_zero_right]
  linarith

structure SeparatedFactors (R : ℝ) (f : ℂ → ℂ) (a b c : ℂ) (U V : ℂ → ℂ) : Prop where
  UAnalytic : AnalyticOnNhd ℂ U (ball (0:ℂ) R)
  VAnalytic : AnalyticOnNhd ℂ V (ball (0:ℂ) R)
  UNotZero : ∀ z ∈ ball (0:ℂ) R, U z ≠ 0
  VNotZero : ∀ z ∈ ball (0:ℂ) R, V z ≠ 0
  atZero : ∀ z ∈ ball (0:ℂ) R, f z=(z-a)*U z
  atOne : ∀ z ∈ ball (0:ℂ) R, f z-1=(z-b)*(z-c)*V z

/-- Divide out one simple zero and the two separate simple 1-points. -/
theorem exists_separated_mark_factors {R : ℝ} {f : ℂ → ℂ} {a b c : ℂ}
    (data : MarkedData R f a b c) : ∃ U V, SeparatedFactors R f a b c U V := by
  have za := norm_small_in_ball data.radius (data.markA.trans (by norm_num : (1:ℝ) ≤ 2))
  have zb := norm_small_in_ball data.radius (data.markB.trans (by norm_num : (1:ℝ) ≤ 2))
  have zc := norm_small_in_ball data.radius (data.markC.trans (by norm_num : (1:ℝ) ≤ 2))
  have zA : f a=0 := (data.zeros a za).2 rfl
  let g : ℂ → ℂ := fun z => f z-1
  have ag : AnalyticOnNhd ℂ g (ball (0:ℂ) R) :=
    fun z hz => (data.analytic z hz).sub analyticAt_const
  have zeroB : g b=0 := sub_eq_zero.mpr ((data.ones b zb).2 (Or.inl rfl))
  have zeroC : g c=0 := sub_eq_zero.mpr ((data.ones c zc).2 (Or.inr rfl))
  have gd (z : ℂ) : deriv g z = deriv f z := by exact deriv_sub_const (f:=f) 1
  have gdB : deriv g b ≠ 0 := gd b ▸ data.simpleB
  have gdC : deriv g c ≠ 0 := gd c ▸ data.simpleC
  let U := removeSimpleRoot f a
  let Vfirst := removeSimpleRoot g b
  let V := removeSimpleRoot Vfirst c
  have aU := removeSimpleRoot_analytic data.analytic za zA data.simpleA
  have aVfirst := removeSimpleRoot_analytic ag zb zeroB gdB
  obtain ⟨vcz, vcs⟩ := removeSimpleRoot_preserves_simple (aVfirst c zc)
    data.bc.symm zeroB zeroC gdC
  have aV := removeSimpleRoot_analytic aVfirst zc vcz vcs
  have uNonzero (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : U z ≠ 0 :=
    removeSimpleRoot_nonzero data.simpleA (fun different ze => different ((data.zeros z hz).1 ze))
  have vNonzero (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : V z ≠ 0 := by
    apply removeSimpleRoot_nonzero vcs
    intro diffC
    by_cases diffB : z=b
    · subst z
      rw [removeSimpleRoot_at g b]
      exact gdB
    · rw [removeSimpleRoot_away g diffB]
      apply div_ne_zero _ (sub_ne_zero.mpr diffB)
      intro ge
      exact ((data.ones z hz).1 (sub_eq_zero.mp ge)).elim diffB diffC
  refine ⟨U,V, aU, aV, uNonzero, vNonzero, fun z _ => eq_mul_removeSimpleRoot zA z, ?_⟩
  intro z _
  change g z = (z-b)*(z-c)*V z
  calc
    _ = (z-b)*Vfirst z := eq_mul_removeSimpleRoot zeroB z
    _ = _ := by
      have eqV : Vfirst z = (z-c)*V z := eq_mul_removeSimpleRoot (f:=Vfirst) vcz z
      rw [eqV, mul_assoc]

theorem exists_mark_exponential_units {R : ℝ} {f : ℂ → ℂ} {a b c : ℂ}
    (data : MarkedData R f a b c) :
    ∃ U V : ℂ → ℂ, AnalyticOnNhd ℂ U (ball (0:ℂ) R) ∧ AnalyticOnNhd ℂ V (ball (0:ℂ) R) ∧
      (∀ z ∈ ball (0:ℂ) R, f z=(z-a)*Complex.exp (U z)) ∧
      (∀ z ∈ ball (0:ℂ) R, f z-1=(z-b)*(z-c)*Complex.exp (V z)) := by
  obtain ⟨u,v,factors⟩ := exists_separated_mark_factors data
  have positive : 0 < R := by linarith [data.radius]
  obtain ⟨U, Ua, Ue⟩ := exists_analytic_log_on_ball positive factors.UAnalytic factors.UNotZero
  obtain ⟨V, Va, Ve⟩ := exists_analytic_log_on_ball positive factors.VAnalytic factors.VNotZero
  refine ⟨U,V,Ua,Va,?_,?_⟩
  · intro z hz
    rw [Ue z hz]
    exact factors.atZero z hz
  · intro z hz
    rw [Ve z hz]
    exact factors.atOne z hz

private theorem exists_critical_unit {R : ℝ} {f : ℂ → ℂ} {x : ℂ} {critical : Bool}
    (large : 39 < R) (analytic : AnalyticOnNhd ℂ f (ball (0:ℂ) R))
    (data : CriticalData critical R f x) :
    ∃ D : ℂ → ℂ, AnalyticOnNhd ℂ D (ball (0:ℂ) R) ∧
      (∀ z ∈ ball (0:ℂ) R, D z ≠ 0) ∧
      ∀ z ∈ ball (0:ℂ) R, deriv f z=(if critical then z-x else 1)*D z := by
  have ad : AnalyticOnNhd ℂ (deriv f) (ball (0:ℂ) R) :=
    fun z hz => (analytic z hz).deriv
  cases critical
  · refine ⟨deriv f, ad, ?_, by intros; simp⟩
    intro z hz ze
    exact Bool.noConfusion (((data.zeros z hz).1 ze).1)
  · have xin := norm_small_in_ball large (data.small rfl)
    have vanish : deriv f x = 0 := (data.zeros x xin).2 ⟨rfl,rfl⟩
    refine ⟨removeSimpleRoot (deriv f) x,
      removeSimpleRoot_analytic ad xin vanish (data.simple rfl), ?_, ?_⟩
    · intro z hz
      exact removeSimpleRoot_nonzero (data.simple rfl) (fun distinct dz => distinct ((data.zeros z hz).1 dz).2)
    · intro z _
      simpa only [ite_true] using eq_mul_removeSimpleRoot vanish z

theorem transformedF_analytic_at {f : ℂ → ℂ} {z : ℂ}
    (atZ : AnalyticAt ℂ f z) (nonzero : f z ≠ 0) : AnalyticAt ℂ (transformedF f) z :=
  (atZ.sub analyticAt_const).div atZ nonzero

theorem markedM_eq_logarithmic_quotient {f : ℂ → ℂ} {z : ℂ}
    (atZ : DifferentiableAt ℂ f z) (nonzero : f z ≠ 0) (notOne : f z ≠ 1) :
    markedM f z = deriv f z/(f z*(f z-1)) := by
  have d := (atZ.hasDerivAt.sub_const 1).div atZ.hasDerivAt nonzero
  have dd : HasDerivAt (transformedF f)
      ((deriv f z*f z-(f z-1)*deriv f z)/(f z)^2) z := d
  unfold markedM
  rw [dd.deriv, transformedF]
  have neDiff := sub_ne_zero.mpr notOne
  field_simp
  ring

/-- Equation (5) for the actual M=F'/F at every point off the three
marks. The critical alternative, not the logarithm L, is the input. -/
theorem exists_marked_log_factorization {R : ℝ} {f : ℂ → ℂ} {a b c x : ℂ} {critical : Bool}
    (marks : MarkedData R f a b c) (criticalData : CriticalData critical R f x) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (ball (0:ℂ) R) ∧
      ∀ z ∈ ball (0:ℂ) R, z ≠ a → z ≠ b → z ≠ c →
        markedM f z =
          (if critical then z-x else 1)*Complex.exp (L z)/markedPolynomial a b c z := by
  obtain ⟨U,V,uv⟩ := exists_separated_mark_factors marks
  obtain ⟨D,Da,Dnz,de⟩ := exists_critical_unit marks.radius marks.analytic criticalData
  let A : ℂ → ℂ := fun z => D z/(U z*V z)
  have Aa : AnalyticOnNhd ℂ A (ball (0:ℂ) R) :=
    fun z hz => (Da z hz).div ((uv.UAnalytic z hz).mul (uv.VAnalytic z hz))
      (mul_ne_zero (uv.UNotZero z hz) (uv.VNotZero z hz))
  have Anz (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : A z ≠ 0 :=
    div_ne_zero (Dnz z hz) (mul_ne_zero (uv.UNotZero z hz) (uv.VNotZero z hz))
  have rp : 0<R := by linarith [marks.radius]
  obtain ⟨L,La,Le⟩ := exists_analytic_log_on_ball rp Aa Anz
  refine ⟨L, La, ?_⟩
  intro z hz za zb zc
  have fz : f z ≠ 0 := fun e => za ((marks.zeros z hz).1 e)
  have fo : f z ≠ 1 := fun e => ((marks.ones z hz).1 e).elim zb zc
  rw [markedM_eq_logarithmic_quotient (marks.analytic z hz).differentiableAt fz fo,
    Le z hz, de z hz, markedPolynomial]
  calc
    _ = ((if critical then z-x else 1)*D z) /
      (((z-a)*U z)*((z-b)*(z-c)*V z)) := by rw [← uv.atOne z hz, uv.atZero z hz]
    _ = _ := by
      unfold A
      field_simp [sub_ne_zero.mpr za, sub_ne_zero.mpr zb, sub_ne_zero.mpr zc,
        uv.UNotZero z hz, uv.VNotZero z hz]

end
end KiwiLean.R400.FixedMarkedFactorization
