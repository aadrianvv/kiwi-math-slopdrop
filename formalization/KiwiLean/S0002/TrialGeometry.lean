import KiwiLean.S0002.EuclideanPerturbation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Module

/-! A literal antiperiodic normal graph over a round great circle. Its
round speed is computed exactly, rather than assuming a graph jet. -/
namespace KiwiLean.S0002.PhysicalFourier
open Real NormedSpace
open scoped InnerProductSpace
noncomputable section

def trialDen (h ε : ℝ) := Real.sqrt (1+(ε*h)^2)
def trialPoint (b n : E) (h ε : ℝ) := (trialDen h ε)⁻¹ • (b+(ε*h) • n)
def trialVel (b v n : E) (h k ε : ℝ) := (trialDen h ε)⁻¹ • v +
  ((ε*k)/(trialDen h ε)^3) • n - ((ε^2*h*k)/(trialDen h ε)^3) • b

theorem trialDen_pos (h ε : ℝ) : 0 < trialDen h ε := by unfold trialDen; positivity

theorem trialDen_sq (h ε : ℝ) : trialDen h ε ^ 2 = 1+(ε*h)^2 := by unfold trialDen; rw [Real.sq_sqrt (by positivity)]

theorem trial_unit (b n : E) (hb : ‖b‖=1) (hn : ‖n‖=1) (hbn : ⟪b,n⟫_ℝ=0) (h ε : ℝ) :
  ‖trialPoint b n h ε‖=1 := by
  have H : ‖b+(ε*h) • n‖^2=1+(ε*h)^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,hbn,norm_smul,Real.norm_eq_abs,hb,hn,mul_zero,mul_one,sq_abs];ring
  have N : ‖b+(ε*h) • n‖=trialDen h ε := by
    unfold trialDen; rw [←H,Real.sqrt_sq (norm_nonneg _)]
  rw [trialPoint,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (trialDen_pos h ε)),N,inv_mul_cancel₀ (trialDen_pos h ε).ne']

theorem trial_velocity (b : ℝ→E) (h : ℝ→ℝ) (n : E) (ε t : ℝ) (v : E) (k : ℝ)
    (hb : HasDerivAt b v t) (hh : HasDerivAt h k t) :
    HasDerivAt (fun x ↦ trialPoint (b x) n (h x) ε) (trialVel (b t) v n (h t) k ε) t := by
  have d0 := (((hh.const_mul ε).pow 2).const_add 1).sqrt (by positivity : 1 + (ε * h t)^2 ≠ 0)
  have d : HasDerivAt (fun x ↦ trialDen (h x) ε) (ε^2*h t*k/trialDen (h t) ε) t := by
    convert d0 using 1
    · funext x; rfl
    · dsimp [trialDen]; field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0<1+(ε*h t)^2)]
  have H := (d.inv (trialDen_pos _ _).ne').smul (hb.add ((hh.const_mul ε).smul_const n))
  convert H using 1
  · unfold trialPoint; rfl
  · unfold trialVel
    simp only [Pi.inv_apply,Pi.add_apply]
    have nz := (trialDen_pos (h t) ε).ne'
    have ds := trialDen_sq (h t) ε
    match_scalars <;> field_simp [nz]
    rw [ds]; ring

theorem trial_speed_sq (b v n : E) (hb : ‖b‖=1) (hv : ‖v‖=1) (hn : ‖n‖=1)
    (hbv : ⟪b,v⟫_ℝ=0) (hbn : ⟪b,n⟫_ℝ=0) (hvn : ⟪v,n⟫_ℝ=0) (h k ε : ℝ) :
    ‖trialVel b v n h k ε‖^2 = (1+(ε*h)^2+(ε*k)^2)/(1+(ε*h)^2)^2 := by
  let d := trialDen h ε
  have d2 : d^2=1+(ε*h)^2 := trialDen_sq h ε
  have nz : d≠0 := (trialDen_pos h ε).ne'
  have O1 : ⟪v,b⟫_ℝ=0 := by rw [real_inner_comm,hbv]
  have O2 : ⟪n,b⟫_ℝ=0 := by rw [real_inner_comm,hbn]
  unfold trialVel
  change ‖d⁻¹ • v + ((ε*k)/d^3) • n - ((ε^2*h*k)/d^3) • b‖^2=_
  rw [norm_sub_sq_real,norm_add_sq_real,inner_add_left]
  simp only [real_inner_smul_left,real_inner_smul_right,hvn,O1,O2,mul_zero,add_zero,sub_zero,
    norm_smul,Real.norm_eq_abs,hb,hv,hn,mul_one,sq_abs]
  rw [←d2]
  field_simp [nz]
  nlinarith only [d2,congrArg (fun x:ℝ=>x*(ε*k)^2) d2]

end
end KiwiLean.S0002.PhysicalFourier
