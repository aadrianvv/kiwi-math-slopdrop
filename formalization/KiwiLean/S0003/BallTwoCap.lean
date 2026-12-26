import KiwiLean.S0003.BallNearEnergy
import KiwiLean.S0003.BallFarEnergy
import KiwiLean.S0003.BallCompactHorizon
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
/-! Genuine all-separations Euclidean two-ball lower bound, straight from
the variational infimum of compactly supported smooth tests.  No optimizer,
Newton shell theorem, dual equilibrium measure or formal shape derivative
is assumed. The reference constant is half the sphere area times d-2. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
open scoped ContDiff

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

def twoBallGain (d:ℕ):ℝ:=min (polarCapShare d) (1/5)

theorem twoBallGain_pos {d:ℕ} (d0:0<d):0<twoBallGain d:=lt_min (polarCapShare_pos d0) (by norm_num)

def smoothEnergySet (μ:Measure H) (A:Set H):Set ℝ :=
  {u|∃F:H→ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀x∈A,1≤F x) ∧
    u=(∫x,‖fderiv ℝ F x‖^2 ∂μ)/2}

def smoothCapacity (μ:Measure H) (A:Set H):ℝ := sInf (smoothEnergySet μ A)

omit [BorelSpace H] [Nontrivial H] in
/-- A genuine smooth admissible test for every bounded set. -/
theorem actual_bump_cost (μ:Measure H) {A:Set H} {R:ℝ}
    (rp:0<R) (cover:A⊆closedBall (0:H) R) : (smoothEnergySet μ A).Nonempty := by
  let f:ContDiffBump (0:H):=⟨R,R+1,rp,by linarith⟩
  refine ⟨_,(f:H→ℝ),f.contDiff,f.hasCompactSupport,?_,rfl⟩
  intro x hx
  have hh:x∈closedBall (0:H) f.rIn:=cover hx
  exact (f.one_of_mem_closedBall hh).ge

theorem two_ball_test_energy (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H=β+2) (F:H→ℝ) (sm:ContDiff ℝ ∞ F)
    (comp:HasCompactSupport F) (e:sphere (0:H) 1) {t:ℝ} (t0:0≤t)
    (dom:∀x∈(closedBall (0:H) 1 ∪ closedBall (t • (e:H)) 1),1≤F x) :
    (β:ℝ)*μ.toSphere.real univ*(1+twoBallGain (Module.finrank ℝ H)*min t 1) ≤
      ∫x,‖fderiv ℝ F x‖^2 ∂μ := by
  let D:= fderiv ℝ F
  have dc:Continuous D := sm.continuous_fderiv (by simp)
  have hd (x:H):HasFDerivAt F (D x) x := (sm.differentiable (by simp)).differentiableAt.hasFDerivAt
  have cg:HasCompactSupport (fun x:H=>‖D x‖^2) :=
    (comp.fderiv (𝕜:=ℝ)).comp_left (g:=fun L:H→L[ℝ]ℝ=>‖L‖^2) (by simp)
  have gi:Integrable (fun x:H=>‖D x‖^2) μ := (dc.norm.pow 2).integrable_of_hasCompactSupport cg
  have d:Module.finrank ℝ H-1=β+1:=by omega
  have vb:0≤(β:ℝ)*μ.toSphere.real univ:=mul_nonneg (Nat.cast_nonneg β) measureReal_nonneg
  have w:0≤twoBallGain (Module.finrank ℝ H):=(twoBallGain_pos Module.finrank_pos).le
  obtain ⟨T,T50,v0,vz⟩:=compact_two_horizon F comp (t • (e:H))
  have one:‖(e:H)‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using e.property
  have rz:dist (0:H) (t • (e:H))=t:=by rw [dist_zero_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t0,one,mul_one]
  by_cases ne:t≤50
  · have near:=actual_near_ball_energy μ β bp d F D hd dc e t0 ne T50 dom v0
    have le:twoBallGain (Module.finrank ℝ H)*min t 1 ≤ polarCapShare (Module.finrank ℝ H)*t := by
      exact (mul_le_mul_of_nonneg_left (min_le_left ..) w).trans (mul_le_mul_of_nonneg_right (min_le_left ..) t0)
    have ge:ballDirichlet μ D 0 T≤∫x,‖D x‖^2 ∂μ:=setIntegral_le_integral gi (Filter.Eventually.of_forall (fun _=>sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left (add_le_add (show (1:ℝ)≤1 from le_rfl) le) vb).trans (near.trans ge)
  · have sp:48<dist (0:H) (t • (e:H)):=by rw [rz];linarith
    have far:=actual_far_ball_energy μ β bp d F D hd dc gi 0 (t • (e:H)) sp (by linarith) dom
      (by simpa only [zero_add] using v0) vz
    have w5:twoBallGain (Module.finrank ℝ H)≤1/5:=min_le_right .. 
    have le:twoBallGain (Module.finrank ℝ H)*min t 1 ≤ 1/5:=by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left (min_le_right t 1) w).trans (by simpa using w5)
    calc
      _ ≤ (β:ℝ)*μ.toSphere.real univ*(1+1/5) := mul_le_mul_of_nonneg_left (by linarith only [le]) vb
      _ = (6/5:ℝ)*β*μ.toSphere.real univ := by ring
      _ ≤ _ := far

/-- All separations, the actual infimum, and a dimension-only constant. -/
theorem actual_two_ball_capacity (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H=β+2) (e:sphere (0:H) 1) {t:ℝ} (t0:0≤t) :
    ((β:ℝ)*μ.toSphere.real univ/2)*(1+twoBallGain (Module.finrank ℝ H)*min t 1) ≤
      smoothCapacity μ (closedBall (0:H) 1 ∪ closedBall (t • (e:H)) 1) := by
  let A:=closedBall (0:H) 1 ∪ closedBall (t • (e:H)) 1
  have ne:(smoothEnergySet μ A).Nonempty:=by
    apply actual_bump_cost μ (R:=t+2) (by linarith)
    intro x h
    change x∈closedBall (0:H) 1 ∨ x∈closedBall (t • (e:H)) 1 at h
    change dist x 0≤_
    have one:‖(e:H)‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using e.property
    rcases h with left|right
    · linarith only [Metric.mem_closedBall.mp left,t0]
    · have tr:=dist_triangle x (t • (e:H)) 0
      rw [dist_zero_right (t • (e:H)),norm_smul,Real.norm_eq_abs,abs_of_nonneg t0,one,mul_one] at tr
      linarith only [tr,Metric.mem_closedBall.mp right]
  apply le_csInf ne
  rintro u ⟨F,sm,comp,dom,rfl⟩
  have l:=two_ball_test_energy μ β bp dim F sm comp e t0 dom
  linarith only [l]

#print axioms actual_bump_cost
#print axioms actual_two_ball_capacity
end KiwiLean.S0003
