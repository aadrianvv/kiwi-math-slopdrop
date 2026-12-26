import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Ring

namespace KiwiLean.R405
open Set Function Complex
noncomputable section

/-- The actual pointwise affine flat differential identity telescopes along
a finite regular orbit. No uniformity of the preimages is assumed. The
singular orbit points may be discarded by the separate finite-fibre law. -/
theorem flat_iterate_scale_regular {g:ℂ→ℂ} {ρ:ℂ→ℝ} {K:Set ℂ} {lam:ℝ}
    (hd : ∀ z∈K,HasDerivAt g (deriv g z) z)
    (scale : ∀ z∈K,g z∈K→‖deriv g z‖*ρ (g z)=lam*ρ z)
    (n:ℕ) (z:ℂ) (good : ∀ j≤n,(g^[j]) z∈K) :
    HasDerivAt (g^[n]) (deriv (g^[n]) z) z ∧
      ‖deriv (g^[n]) z‖*ρ ((g^[n]) z)=lam^n*ρ z := by
  induction n with
  | zero =>
    simp only [iterate_zero,id_eq,pow_zero,one_mul]
    have H := hasDerivAt_id z
    rw [H.deriv]
    simpa using H
  | succ n ih =>
    have H := ih (fun j hj=>good j (Nat.le_succ_of_le hj))
    have L := hd ((g^[n]) z) (good n (Nat.le_succ n))
    have S := scale ((g^[n]) z) (good n (Nat.le_succ n)) (by simpa only [iterate_succ_apply'] using good (n+1) le_rfl)
    have D := L.comp z H.1
    rw [←iterate_succ'] at D
    refine ⟨D.deriv ▸ D,?_⟩
    rw [D.deriv,norm_mul,iterate_succ_apply',pow_succ]
    calc
      _ = ‖deriv (g^[n]) z‖*(‖deriv g ((g^[n]) z)‖*ρ (g ((g^[n]) z))) := by ring
      _ = lam*(‖deriv (g^[n]) z‖*ρ ((g^[n]) z)) := by rw [S];ring
      _ = _ := by rw [H.2];ring

#print axioms flat_iterate_scale_regular
end
end KiwiLean.R405
