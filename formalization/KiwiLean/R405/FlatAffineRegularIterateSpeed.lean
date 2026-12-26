import KiwiLean.R405.FlatIterateScaleRegular
import KiwiLean.R405.ChordalVelocity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

namespace KiwiLean.R405
open Set Function Complex
noncomputable section

/-- At every regular affine orbit, the actual stereographic velocity of an
iterate on an input real curve is bounded by the input cone speed, uniformly
in the iterate. This binds the true complex scaling law to a physical
chordal displacement, not just to a scalar test. -/
theorem flat_affine_regular_iterate_chordal_speed {g:ℂ→ℂ} {ρ:ℂ→ℝ} {K:Set ℂ} {lam c:ℝ}
    (l0:0≤lam) (l1:lam≤1) (cp:0<c)
    (hn:∀ z∈K,0≤ρ z)
    (lower:∀ z∈K,c/(1+normSq z)≤ρ z)
    (hd : ∀ z∈K,HasDerivAt g (deriv g z) z)
    (scale : ∀ z∈K,g z∈K→‖deriv g z‖*ρ (g z)=lam*ρ z)
    (n:ℕ) {γ:ℝ→ℂ} {t:ℝ} {w:ℂ} (ht:HasDerivAt γ w t)
    (good : ∀ j≤n,(g^[j]) (γ t)∈K) :
    ∃ V:ℂ×ℝ,HasDerivAt (fun s:ℝ=>chordalFinite ((g^[n]) (γ s))) V t ∧
      ‖V‖≤(6/c)*ρ (γ t)*‖w‖ := by
  obtain ⟨H,S⟩ := flat_iterate_scale_regular hd scale n (γ t) good
  let y := (g^[n]) (γ t)
  let A := ‖deriv (g^[n]) (γ t)‖
  let d := 1+normSq y
  have dp:0<d:=by dsimp [d];linarith [normSq_nonneg y]
  obtain ⟨V,hV,bV⟩ := chordal_velocity_bound (H.scomp t ht)
  refine ⟨V,hV,?_⟩
  have ey : y∈K := good n le_rfl
  have ez : γ t∈K := good 0 (Nat.zero_le n)
  have L : c/d≤ρ y := lower y ey
  have B : (6/d)*A≤(6/c)*(A*ρ y) := by
    have H := mul_le_mul_of_nonneg_right L (norm_nonneg (deriv (g^[n]) (γ t)))
    have eq : (6/d)*A=(6/c)*(A*(c/d)) := by field_simp [cp.ne',dp.ne']
    rw [eq]
    exact mul_le_mul_of_nonneg_left (by simpa [A,mul_comm] using H) (by positivity)
  have C : A*ρ y≤ρ (γ t) := by
    change ‖deriv (g^[n]) (γ t)‖*ρ ((g^[n]) (γ t))≤_
    rw [S]
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ l0 l1 : lam^n≤1) (hn _ ez)
  calc
    ‖V‖≤(6/d)*‖w • deriv (g^[n]) (γ t)‖ := bV
    _ = ((6/d)*A)*‖w‖ := by rw [smul_eq_mul,norm_mul];unfold A;ring
    _ ≤ ((6/c)*(A*ρ y))*‖w‖ := mul_le_mul_of_nonneg_right B (norm_nonneg w)
    _ ≤ (6/c)*ρ (γ t)*‖w‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left C (by positivity)) (norm_nonneg w)

#print axioms flat_affine_regular_iterate_chordal_speed
end
end KiwiLean.R405
