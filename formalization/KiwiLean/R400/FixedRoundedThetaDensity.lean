import KiwiLean.R400.FixedThetaTargetChanges
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transport the rounded target density through actual modular reduction

Apply the exact modular model, not an assumed reduced theta parameter.
A determinant-one fractional map transforms its imaginary part and
derivative by the same factor. Thus the derivative of the corresponding
anharmonic transform on the reduced point has precisely the normalized
cost of the original actual lambda value.
-/

namespace KiwiLean.R400.FixedRoundedThetaDensity

open Set Filter Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open scoped Topology MatrixGroups
open JacobiProduct ThetaLambdaLaw LambdaFiniteSymmetries
open FixedThetaReducedBound FixedThetaTargetChanges
noncomputable section

private def moeb (g : SL(2,ℤ)) (z : ℂ) : ℂ :=
  UpperHalfPlane.num (g : GL (Fin 2) ℝ) z / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z

private theorem moeb_coe (g : SL(2,ℤ)) (p : ℍ) : moeb g (p:ℂ) = ((g • p : ℍ):ℂ) := by
  unfold moeb
  rw [ModularGroup.sl_moeb]
  exact (UpperHalfPlane.coe_smul_of_det_pos (by simp) p).symm

private theorem moeb_deriv (g : SL(2,ℤ)) (p : ℍ) :
    HasDerivAt (moeb g) (1/(UpperHalfPlane.denom (g : GL (Fin 2) ℝ) (p:ℂ))^2) (p:ℂ) := by
  let M : GL (Fin 2) ℝ := g
  have det : M 0 0*M 1 1-M 0 1*M 1 0=1 := by
    rw [← Matrix.det_fin_two]
    exact Matrix.SpecialLinearGroup.det_coe
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) g)
  have detC : (M 0 0:ℂ)*(M 1 1:ℂ)-(M 0 1:ℂ)*(M 1 0:ℂ)=1 := by exact_mod_cast det
  have hnum := ((hasDerivAt_id (p:ℂ)).const_mul (M 0 0:ℂ)).add_const (M 0 1:ℂ)
  have hden := ((hasDerivAt_id (p:ℂ)).const_mul (M 1 0:ℂ)).add_const (M 1 1:ℂ)
  have h : HasDerivAt (moeb g) _ (p:ℂ) :=
    hnum.div hden (UpperHalfPlane.denom_ne_zero M p)
  apply h.congr_deriv
  unfold UpperHalfPlane.denom
  apply congrArg (fun x : ℂ => x/(((M 1 0:ℂ)*(p:ℂ)+(M 1 1:ℂ))^2))
  calc
    _ = (M 0 0:ℂ)*(M 1 1:ℂ)-(M 0 1:ℂ)*(M 1 0:ℂ) := by
      simp only [id_eq,mul_one]
      ring
    _ = _ := detC

private theorem moeb_height_identity (g : SL(2,ℤ)) (p : ℍ) :
    ‖deriv (moeb g) (p:ℂ)‖*p.im=(g • p).im := by
  rw [(moeb_deriv g p).deriv,norm_div,norm_one,norm_pow,Complex.sq_norm,
    one_div,mul_comm,← div_eq_mul_inv,ModularGroup.im_smul_eq_div_normSq]

/-- The actual worldwide theta derivative bound with rounded constant
11/2. This is enough for (107) and was not imported as Hempel. -/
theorem rounded_theta_density {τ : ℂ} (inside : τ∈upper) :
    RoundedGood thetaLambda τ := by
  let p : ℍ := ⟨τ,inside⟩
  obtain ⟨γ,reduced⟩ := ModularGroup.exists_smul_mem_fd p
  let ρ : ℍ := γ • p
  let g : SL(2,ℤ) := γ⁻¹
  have gp : g • ρ = p := inv_smul_smul γ p
  have point : moeb g (ρ:ℂ)=(p:ℂ) := by rw [moeb_coe,gp]
  obtain ⟨i,e⟩ := exists_uniform_symmetry g
  have value (u : ℂ) (hu : u∈upper) :
      thetaLambda (moeb g u)=targetSym i (thetaLambda u) := by
    let v : ℍ := ⟨u,hu⟩
    have e' := e v
    simpa only [upperLambda, ← moeb_coe] using e'
  have nearby : (fun u => thetaLambda (moeb g u)) =ᶠ[nhds (ρ:ℂ)]
      (fun u => targetSym i (thetaLambda u)) :=
    Filter.eventually_of_mem (isOpen_upper.mem_nhds ρ.im_pos) (fun u hu => value u hu)
  have boundReduced := target_change_good ρ.im_pos (reduced_envelope ρ.im_pos (reduced_height reduced)) i
  have dTheta : HasDerivAt thetaLambda (deriv thetaLambda (p:ℂ)) (moeb g (ρ:ℂ)) := by
    rw [point]
    exact (thetaLambdaData.derivative (p:ℂ) inside).differentiableAt.hasDerivAt
  have chain := (dTheta.comp (ρ:ℂ) (moeb_deriv g ρ)).deriv
  have dMove := (moeb_deriv g ρ).deriv
  rw [← dMove] at chain
  change deriv (fun u => thetaLambda (moeb g u)) (ρ:ℂ) =
    deriv thetaLambda (p:ℂ)*deriv (moeb g) (ρ:ℂ) at chain
  have dh := nearby.deriv_eq.symm.trans chain
  unfold RoundedGood at boundReduced ⊢
  have normId : ‖deriv (moeb g) (ρ:ℂ)‖*(ρ:ℂ).im=p.im := by
    change ‖deriv (moeb g) (ρ:ℂ)‖*ρ.im=p.im
    rw [moeb_height_identity,gp]
  have v : targetSym i (thetaLambda (ρ:ℂ))=thetaLambda (p:ℂ) := by
    rw [← value _ ρ.im_pos,point]
  rw [dh,norm_mul,mul_assoc,normId] at boundReduced
  simp only [v] at boundReduced
  change ‖deriv thetaLambda τ‖*τ.im ≤
    ‖thetaLambda τ‖*(11/2+|Real.log ‖thetaLambda τ‖|) at boundReduced
  exact boundReduced

end
end KiwiLean.R400.FixedRoundedThetaDensity
