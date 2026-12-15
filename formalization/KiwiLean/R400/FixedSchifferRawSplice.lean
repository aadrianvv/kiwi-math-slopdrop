import KiwiLean.R400.FixedSchifferCollarRegularity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual smooth single-pole Schiffer splice

Use a genuine smooth bump, holomorphically remove f'v at the chosen
pole, and glue to the checked exterior map. The compact transition
collar is supplied with its original noncritical geometry. The
splice preserves omission on the full inner closed disk and has
the exact Beltrami equation with a compactly supported O(t²) coefficient.
The subsequent construction of a source straightener is not assumed.
-/

namespace KiwiLean.R400.FixedSchifferRawSplice

open Set Metric Filter Complex
open scoped Topology ContDiff
open FixedSchifferInnerPatch FixedSchifferExterior FixedSchifferCollarMatch
open FixedSchifferStraighteningControl FixedSchifferCollarRegularity
noncomputable section

def transition {x : ℂ} (bump : ContDiffBump x) : Set ℂ :=
  closedBall x bump.rOut ∩ (ball x bump.rIn)ᶜ

def outsideCutoff {x : ℂ} (bump : ContDiffBump x) (z : ℂ) : ℂ :=
  1-((bump z:ℝ):ℂ)

def rawSplice {x : ℂ} (bump : ContDiffBump x) (C : ℝ)
    (f v E : ℂ → ℂ) (t : ℝ) : ℂ → ℂ :=
  collarBlend (outsideCutoff bump) (fun u => f (adjustedMotion C v t u))
    (fun u => f u+(t:ℂ)*E u)

def supportedBeltrami (K : Set ℂ) (g : ℂ→ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z∈K then wirtingerBar (fderiv ℝ g z)/wirtinger (fderiv ℝ g z) else 0

theorem cutoff_smooth {x : ℂ} (bump : ContDiffBump x) : ContDiff ℝ ∞ (outsideCutoff bump) :=
  contDiff_const.sub (Complex.ofRealCLM.contDiff.comp bump.contDiff)

theorem rawSplice_eq_inner {x z : ℂ} (bump : ContDiffBump x) (C t : ℝ) (f v E : ℂ→ℂ)
    (h : z∈closedBall x bump.rIn) : rawSplice bump C f v E t z=f z+(t:ℂ)*E z := by
  simp only [rawSplice,collarBlend,outsideCutoff,bump.one_of_mem_closedBall h,ofReal_one,sub_self,
    zero_mul,add_zero]

theorem rawSplice_eq_outer {x z : ℂ} (bump : ContDiffBump x) (C t : ℝ) (f v E : ℂ→ℂ)
    (h : bump.rOut≤dist z x) : rawSplice bump C f v E t z=f (adjustedMotion C v t z) := by
  simp only [rawSplice,collarBlend,outsideCutoff,bump.zero_of_le_dist h,ofReal_zero,sub_zero,one_mul]
  ring

private theorem bar_zero_at_analytic {g : ℂ→ℂ} {z : ℂ} (ha : AnalyticAt ℂ g z) :
    wirtingerBar (fderiv ℝ g z)=0 := by
  let A := deriv g z
  let T := (ContinuousLinearMap.toSpanSingleton ℂ A).restrictScalars ℝ
  have df : HasFDerivAt g T z := ha.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have linear (u : ℂ) : T u=u*A := rfl
  rw [df.fderiv]
  simp only [wirtingerBar,linear,one_mul]
  ring_nf
  rw [I_sq]
  ring

private theorem derivative_eq_routine {x z : ℂ} {f v E : ℂ→ℂ} {R C t : ℝ}
    (bump : ContDiffBump x) (zD : z∈ball (0:ℂ) R) (zNe : z≠x)
    (hE : ∀ u∈ball (0:ℂ) R, u≠x → E u=deriv f u*v u) :
    rawSplice bump C f v E t =ᶠ[nhds z]
      collarBlend (outsideCutoff bump) (fun u => f (adjustedMotion C v t u)) (innerFamily f v t) := by
  filter_upwards [isOpen_ball.mem_nhds zD,isOpen_ne.mem_nhds zNe] with u hu hne
  simp only [rawSplice,collarBlend,innerFamily,hE u hu hne]

private theorem transition_nonempty {x : ℂ} (bump : ContDiffBump x) : (transition bump).Nonempty := by
  refine ⟨x+(bump.rIn:ℂ),?_ ⟩
  have dd : dist (x+(bump.rIn:ℂ)) x=bump.rIn := by
    rw [dist_eq_norm,show x+(bump.rIn:ℂ)-x=(bump.rIn:ℂ) by ring,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos bump.rIn_pos]
  exact ⟨mem_closedBall.mpr (dd.trans_le bump.rIn_lt_rOut.le),fun h => (mem_ball.mp h).ne dd⟩

/-- Construct the smooth pre-straightening function for one genuine reflected
pole field. The coefficient is explicitly extended by zero off the compact collar. -/
theorem exists_one_pole_raw_splice {R r : ℝ} {x : ℂ} {f : ℂ→ℂ} {n : ℕ}
    (bump : ContDiffBump x) (rPos : 0<r) (rSmall : r<bump.rIn)
    (buffer : ‖x‖+bump.rOut<R) (disk : closedBall x bump.rOut ⊆ ball (0:ℂ) R)
    (analytic : AnalyticOnNhd ℂ f (ball (0:ℂ) R))
    (orderCase : n=1 ∨ n=2) (order : (n:ℕ∞)≤analyticOrderAt (deriv f) x) (coeff : ℂ)
    (noMarks : ∀ z∈closedBall x bump.rOut, f z≠0 ∧ f z≠1)
    (noCritical : ∀ z∈transition bump, deriv f z≠0) :
    ∃ (E : ℂ→ℂ) (C ε M : ℝ), 0<C ∧ 0<ε ∧ 0≤M ∧
      ∀ t : ℝ, |t|<ε →
        let g := rawSplice bump C f (schifferField R n coeff x) E t
        let μ := supportedBeltrami (transition bump) g
        ContDiffOn ℝ ∞ g (ball (0:ℂ) R) ∧
        (∀ z∈closedBall x bump.rOut, g z≠0 ∧ g z≠1) ∧
        (∀ z∈ball (0:ℂ) R, wirtingerBar (fderiv ℝ g z)=μ z*wirtinger (fderiv ℝ g z)) ∧
        (∀ z : ℂ, ‖μ z‖≤M*t^2) := by
  classical
  have routp : 0<bump.rOut := bump.rIn_pos.trans bump.rIn_lt_rOut
  have xIn : x∈ball (0:ℂ) R := disk (mem_closedBall_self routp.le)
  have Rpos : 0<R := (norm_nonneg _).trans_lt (by simpa only [mem_ball,dist_zero_right] using xIn)
  let v := schifferField R n coeff x
  obtain ⟨E,ae,actual⟩ := exists_holomorphic_pole_product analytic xIn order coeff
  have outerGap : ‖x‖+r<R := by linarith [bump.rIn_lt_rOut]
  obtain ⟨C,ε₀,Cp,ε₀p,ext⟩ :=
    exists_actual_pole_exterior Rpos rPos outerGap analytic coeff orderCase
  let K := transition bump
  have kc : IsCompact K := (isCompact_closedBall x bump.rOut).inter_right isOpen_ball.isClosed_compl
  have kD : K ⊆ ball (0:ℂ) R := inter_subset_left.trans disk
  have kOutside : K ⊆ exterior R r x := by
    intro z hz
    refine ⟨kD hz,?_⟩
    intro h
    exact hz.2 (mem_ball.mpr ((mem_closedBall.mp h).trans_lt rSmall))
  have vA : AnalyticOnNhd ℂ v K :=
    (schifferField_analytic_closedExterior Rpos rPos
      (by simpa only [mem_ball,dist_zero_right] using xIn) n coeff).mono
      (kOutside.trans
        (inter_subset_inter ball_subset_closedBall (compl_subset_compl.2 ball_subset_closedBall)))
  have legal (t : ℝ) (ht : |t|≤ε₀/2) (z : ℂ) (hz : z∈K) :
      AnalyticAt ℂ f (adjustedMotion C v t z) :=
    analytic _ ((ext t (by linarith)).1 (kOutside hz))
  obtain ⟨ε₁,m,M,ε₁p,mp,Mp,collar⟩ := actual_collar_beltrami_and_omission
    kc (transition_nonempty bump) (analytic.mono kD) vA
    ((cutoff_smooth bump).of_le (by simp : (1:WithTop ℕ∞)≤∞))
    (by positivity : 0<ε₀/2) legal (fun z hz => noMarks z hz.1) noCritical
  obtain ⟨ε₂,ε₂p,innerOmit⟩ := omits_two_on_compact_under_small_shift
    (isCompact_closedBall x bump.rOut) ⟨x,mem_closedBall_self routp.le⟩
    (analytic.continuousOn.mono disk) (ae.continuousOn.mono disk) noMarks
  let ε := min ε₀ (min ε₁ ε₂)
  refine ⟨E,C,ε,M,Cp,lt_min ε₀p (lt_min ε₁p ε₂p),Mp,?_⟩
  intro t ht
  let outer : ℂ→ℂ := fun z => f (adjustedMotion C v t z)
  let inner : ℂ→ℂ := fun z => f z+(t:ℂ)*E z
  let g := rawSplice bump C f v E t
  let μ := supportedBeltrami K g
  have h₀ := ht.trans_le (min_le_left ε₀ (min ε₁ ε₂))
  have h₁ := ht.trans_le ((min_le_right ε₀ (min ε₁ ε₂)).trans (min_le_left _ _))
  have h₂ := ht.trans_le ((min_le_right ε₀ (min ε₁ ε₂)).trans (min_le_right _ _))
  have aInner (z : ℂ) (hz : z∈ball (0:ℂ) R) : AnalyticAt ℂ inner z :=
    (analytic z hz).add (analyticAt_const.mul (ae z hz))
  have gInner (z : ℂ) (hz : z∈ball x bump.rIn) : g =ᶠ[nhds z] inner := by
    filter_upwards [isOpen_ball.mem_nhds hz] with u hu
    exact rawSplice_eq_inner bump C t f v E (ball_subset_closedBall hu)
  have gOuter (z : ℂ) (hz : z∈(closedBall x bump.rOut)ᶜ) : g =ᶠ[nhds z] outer := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with u hu
    exact rawSplice_eq_outer bump C t f v E (le_of_lt (lt_of_not_ge (fun h => hu (mem_closedBall.mpr h))))
  have aOuter (z : ℂ) (hz : z∈ball (0:ℂ) R) (h : z∉ball x bump.rIn) : AnalyticAt ℂ outer z := by
    apply (ext t h₀).2
    exact ⟨hz,fun hc => h (mem_ball.mpr ((mem_closedBall.mp hc).trans_lt rSmall))⟩
  have smooth : ContDiffOn ℝ ∞ g (ball (0:ℂ) R) := by
    intro z hz
    by_cases inside : z∈ball x bump.rIn
    · exact (((aInner z hz).congr (gInner z inside).symm).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
    · have ai : ContDiffAt ℝ ∞ inner z := (aInner z hz).contDiffAt.restrict_scalars ℝ
      have ao : ContDiffAt ℝ ∞ outer z := (aOuter z hz inside).contDiffAt.restrict_scalars ℝ
      exact (ai.add ((cutoff_smooth bump).contDiffAt.mul (ao.sub ai))).contDiffWithinAt
  have off (z : ℂ) (hz : z∈ball (0:ℂ) R) (outside : z∉K) : AnalyticAt ℂ g z := by
    by_cases tin : z∈ball x bump.rIn
    · exact (aInner z hz).congr (gInner z tin).symm
    · have tout : z∈(closedBall x bump.rOut)ᶜ := fun hc => outside ⟨hc,tin⟩
      exact (aOuter z hz tin).congr (gOuter z tout).symm
  have collarResults (z : ℂ) (hz : z∈K) :
      g z≠0 ∧ g z≠1 ∧ m≤‖wirtinger (fderiv ℝ g z)‖ ∧
      ‖wirtingerBar (fderiv ℝ g z)/wirtinger (fderiv ℝ g z)‖≤M*t^2 := by
    have notX : z≠x := by
      intro eq
      have dd : dist z x=0 := by rw [eq,dist_self]
      exact hz.2 (mem_ball.mpr (dd.trans_lt bump.rIn_pos))
    let g0 := collarBlend (outsideCutoff bump) outer (innerFamily f v t)
    have same : g =ᶠ[nhds z] g0 := derivative_eq_routine bump (kD hz) notX actual
    have r := collar t h₁.le z hz
    change g0 z≠0 ∧ g0 z≠1 ∧ m≤‖wirtinger (fderiv ℝ g0 z)‖ ∧
      ‖wirtingerBar (fderiv ℝ g0 z)/wirtinger (fderiv ℝ g0 z)‖≤M*t^2 at r
    rwa [← same.eq_of_nhds,← same.fderiv_eq (𝕜:=ℝ)] at r
  have innerResults (z : ℂ) (hz : z∈closedBall x bump.rOut) : g z≠0 ∧ g z≠1 := by
    by_cases hin : z∈ball x bump.rIn
    · simpa only [(gInner z hin).eq_of_nhds] using innerOmit t h₂ z hz
    · exact ⟨(collarResults z ⟨hz,hin⟩).1,(collarResults z ⟨hz,hin⟩).2.1⟩
  refine ⟨smooth,innerResults,?_,?_⟩
  · intro z hz
    change wirtingerBar (fderiv ℝ g z) = μ z*wirtinger (fderiv ℝ g z)
    by_cases hk : z∈K
    · have nz : wirtinger (fderiv ℝ g z) ≠ 0 :=
        norm_pos_iff.mp (mp.trans_le (collarResults z hk).2.2.1)
      rw [show μ z=wirtingerBar (fderiv ℝ g z)/wirtinger (fderiv ℝ g z) by
        simp [μ,supportedBeltrami,hk],div_mul_cancel₀ _ nz]
    · rw [show μ z=0 by simp [μ,supportedBeltrami,hk],zero_mul]
      exact bar_zero_at_analytic (off z hz hk)
  · intro z
    change ‖μ z‖≤M*t^2
    by_cases hk : z∈K
    · simpa only [μ,supportedBeltrami,ite_eq_left hk] using (collarResults z hk).2.2.2
    · simpa only [μ,supportedBeltrami,ite_eq_right hk,norm_zero] using mul_nonneg Mp (sq_nonneg t)

end
end KiwiLean.R400.FixedSchifferRawSplice
