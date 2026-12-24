import KiwiLean.R404.Dec24ShapeWeightedAtoms
import KiwiLean.R404.ShellFourier

/-! Scale-correct Fourier inversion for the terminal, marked cluster
volume. The two square-root arm factors come from unconditional spatial
energy and the original Fisher terminal reservoir, respectively. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators

theorem marked_energy_times_arm {R r a e Q : ℝ} (rp : 0<r) (rr : r≤R) (ap : 0≤a) (ep : 0≤e)
    (Q0 : 0≤Q) (en : R^a*e^2≤Q) :
    e*Real.sqrt (r^(-a)) ≤ Real.sqrt Q*r^(-a) := by
  have Rp := rp.trans_le rr
  have sq : e^2 ≤ Q*r^(-a) := by
    rw [Real.rpow_neg rp.le,←div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos rp a)).mpr
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow rp.le rr ap) (sq_nonneg _)).trans (mul_comm (e^2) (R^a) ▸ en)
  have ss := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_sq ep,Real.sqrt_mul Q0] at ss
  exact (mul_le_mul_of_nonneg_right ss (Real.sqrt_nonneg _)).trans_eq (by
    rw [mul_assoc,Real.mul_self_sqrt (Real.rpow_nonneg rp.le _)])

theorem marked_diff_from_terminal {m : ℕ} (p : Set.Icc (0:ℝ) 1) {r R Q E γ:ℝ}
    (rp : 0<r) (rr:r≤R) (Q0 : 0≤Q) (E0 : 0≤E) (gp : 0<γ)
    (L : Finset (Fin m→Site)) (w : (Fin m→Site)→ℝ)
    (energy : R^armExponent*(markedEnergy p r L (fun x=>(w x:ℂ)))^2 ≤ Q)
    (envelope : ∀θ∈Icc (-π) π, ‖markedCF p r L (fun x=>(w x:ℂ)) θ‖ ≤
      markedEnergy p r L (fun x=>(w x:ℂ))*
        (E*Real.sqrt (r^(-armExponent))*Real.exp (-(γ*r)*|θ|^(1/volumeExponent)))) (j n:ℕ) :
    |diff j (markedPolyAtom p r L w) n| ≤ (fourierConstant volumeExponent γ j *(Real.sqrt Q*E))*
      r^(-(armExponent+volumeExponent*(1+j))) := by
  let e:=markedEnergy p r L (fun x=>(w x:ℂ))
  have ep : 0≤e := Real.sqrt_nonneg _
  have small := marked_energy_times_arm rp rr (show 0≤armExponent by norm_num [armExponent]) ep Q0 energy
  let D := Real.sqrt Q * E
  have D0 : 0≤D := mul_nonneg (Real.sqrt_nonneg _) E0
  have env : ShellFourierEnvelope (markedPolyAtom p r L w) (D*r^(-armExponent)) γ r volumeExponent := by
    intro θ hθ
    rw [markedPolyAtom_characteristic]
    apply (envelope θ hθ).trans
    let x := Real.exp (-(γ*r)*|θ|^(1/volumeExponent))
    change e*(E*Real.sqrt (r^(-armExponent))*x)≤(D*r^(-armExponent))*x
    calc
      _ = (e*Real.sqrt (r^(-armExponent)))*E*x := by ring
      _ ≤ (Real.sqrt Q*r^(-armExponent))*E*x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small E0) (Real.exp_pos _).le
      _ = _ := by dsimp only [D]; ring
  have b := diff_le_of_shellFourier (markedPolyAtom_summable p r L w)
    (mul_nonneg D0 (Real.rpow_nonneg rp.le _)) gp rp (by norm_num [volumeExponent]) env j n
  have power : -armExponent - volumeExponent*((j+1:ℕ):ℝ) = -(armExponent+volumeExponent*(1+j)) := by push_cast; ring
  rwa [←mul_assoc,mul_div_assoc,←Real.rpow_natCast (r ^ volumeExponent),←Real.rpow_mul rp.le,
    ←Real.rpow_sub rp,power] at b

#print axioms marked_diff_from_terminal
end KiwiLean.R404.Triangular
end
