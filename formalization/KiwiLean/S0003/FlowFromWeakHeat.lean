import KiwiLean.S0003.GroundFlow
import KiwiLean.S0003.PolarizationFromParallelogram
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace KiwiLean.S0003.Rayleigh
open Set Filter Real
open scoped Topology RealInnerProductSpace
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {Q : Form F} {K : Submodule ℝ F}

private theorem polar_ground (h : Ground Q K) {f : F} (hf : f∈K) :
    energyPolar Q.energy f h.φ = bottom Q K * ⟪f,h.φ⟫ := by
  have p := h.weak f hf 1
  have m := h.weak f hf (-1)
  simp only [one_smul,neg_smul] at p m
  rw [← sub_eq_add_neg] at m
  unfold energyPolar
  linarith

private theorem polar_self (f : F) : energyPolar Q.energy f f = Q.energy f := by
  have z : Q.energy 0 = 0 := by simpa using Q.hom 0 f
  unfold energyPolar
  rw [sub_self,z,← two_smul ℝ f,Q.hom]
  ring

/-- The actual projected initial state need not equal the unrestricted constant.
On the killed subspace its inner product with the genuine ground function is
that of the constant, as follows from orthogonal projection. The weak heat
identity, rather than a presumed spectral expansion, gives both dissipation
and the exact ground projection. -/
def flow_of_weak_heat (h : Ground Q K) (u du : ℝ → F)
    (hc : ContinuousOn u (Ici 0))
    (htrace : ∀ t,0<t → u t∈K)
    (hd : ∀ t,0<t → HasDerivAt u (du t) t)
    (hweak : ∀ t,0<t → ∀ v∈K,⟪du t,v⟫ = -energyPolar Q.energy (u t) v)
    (hstart : ⟪u 0,h.φ⟫ = Q.V*Q.mean h.φ)
    (hnorm : ‖u 0‖^2≤Q.V) : Flow h := by
  let b := bottom Q K
  have A (t : ℝ) (ht : 0<t) : HasDerivAt (fun s => ⟪u s,h.φ⟫)
      (-b*⟪u t,h.φ⟫) t := by
    have H := (hd t ht).inner ℝ (hasDerivAt_const t h.φ)
    simp only [inner_zero_right,zero_add] at H
    rw [hweak t ht h.φ h.trace,polar_ground h (htrace t ht)] at H
    simpa [b,neg_mul] using H
  let f := fun t => ⟪u t,h.φ⟫ * exp (b*t)
  have D (t : ℝ) (ht : 0<t) : HasDerivAt f 0 t := by
    have H := (A t ht).mul (((hasDerivAt_id' t).const_mul b).exp)
    apply H.congr_deriv
    ring
  have Fc : ContinuousOn f (Ici 0) := (hc.inner continuousOn_const).mul
    (continuous_const.mul continuous_id).rexp.continuousOn
  have lo : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) Fc (f' := fun _=>0) ?_ (by simp)
    intro x hx
    rw [interior_Ici] at hx
    exact (D x hx).hasDerivWithinAt
  have hi : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) Fc (f' := fun _=>0) ?_ (by simp)
    intro x hx
    rw [interior_Ici] at hx
    exact (D x hx).hasDerivWithinAt
  have P (t : ℝ) (ht : 0≤t) : ⟪u t,h.φ⟫=h.coef t*Q.V := by
    have G := le_antisymm (lo ((show (0:ℝ)∈Ici 0 by simp)) ht ht) (hi ((show (0:ℝ)∈Ici 0 by simp)) ht ht)
    change ⟪u t,h.φ⟫*exp (b*t) = ⟪u 0,h.φ⟫*exp (b*0) at G
    rw [hstart,mul_zero,exp_zero,mul_one] at G
    rw [Ground.coef,neg_mul,exp_neg]
    have hp := exp_pos (b*t)
    change ⟪u t,h.φ⟫ = (exp (b*t))⁻¹ * Q.mean h.φ * Q.V
    calc
      ⟪u t,h.φ⟫ = (Q.V*Q.mean h.φ) / exp (b*t) := (eq_div_iff hp.ne').mpr G
      _ = _ := by ring
  have Diss (t : ℝ) (ht : 0<t) : HasDerivAt (fun s=>‖u s‖^2) (-2*Q.energy (u t)) t := by
    have H := (hd t ht).norm_sq
    rw [real_inner_comm (du t) (u t), hweak t ht (u t) (htrace t ht), polar_self] at H
    convert H using 1; ring
  have B : AntitoneOn (fun s=>‖u s‖^2) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (hc.norm.pow 2) (f':=fun t => -2*Q.energy (u t)) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (Diss t ht).hasDerivWithinAt
    · intro t ht
      linarith [Q.nn (u t)]
  exact ⟨u,htrace,fun t ht=>(B (show (0:ℝ)∈Ici 0 by simp) ht ht).trans hnorm,P,Diss⟩

#print axioms flow_of_weak_heat
end
end KiwiLean.S0003.Rayleigh
