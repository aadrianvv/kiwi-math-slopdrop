import KiwiLean.S0047.ProjectedPacketProduct
import Mathlib.LinearAlgebra.Vandermonde
/-! Literal algebraic powers for the Specht flag wedge. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl OAI.Saxl.FlagColumns Matrix

def powerLetters {d : ℕ} (a : Fin d→ℝ) (i : ℕ) (c : Fin d) : ℂ := (a c : ℂ)^i

theorem wedge_power_test {n d : ℕ} (a : Fin d→ℝ) (w : Fin n→Fin d) :
    wedge n (powerLetters a) w=(Matrix.vandermonde (fun i => (a (w i) : ℂ))).det := by
  rw [←Matrix.det_transpose,Matrix.det_apply']
  simp only [wedge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,signC_def]
  rfl

theorem sorted_vandermonde_pos {n : ℕ} (z : Fin n→ℝ) (h : StrictMono z) :
    0<(Matrix.vandermonde z).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_pos (fun i _ => Finset.prod_pos (fun j hj => sub_pos.mpr (h (Finset.mem_Ioi.mp hj))))

theorem wedge_power_real {n d : ℕ} (a : Fin d→ℝ) (w : Fin n→Fin d) :
    wedge n (powerLetters a) w=((Matrix.vandermonde (fun i=>a (w i))).det : ℝ) := by
  rw [wedge_power_test,Matrix.det_vandermonde,Matrix.det_vandermonde]; push_cast; rfl

theorem signed_column_sum {r h : ℕ} (top : Fin r→ℝ) (all : Fin h→ℝ)
    (ρ : (Equiv.Perm (Fin r))→Equiv.Perm (Fin h)) (hs : ∀ τ, Equiv.Perm.sign (ρ τ)=Equiv.Perm.sign τ) :
    (∑ τ : Equiv.Perm (Fin r), (∏ i : Fin r,top (τ i)^i.val)*
      (Matrix.vandermonde (all ∘ ρ τ)).det)=(Matrix.vandermonde top).det*(Matrix.vandermonde all).det := by
  classical
  have E (τ : Equiv.Perm (Fin r)) : (Matrix.vandermonde (all ∘ ρ τ)).det =
      ((Equiv.Perm.sign τ : ℤ):ℝ)*(Matrix.vandermonde all).det := by
    change ((Matrix.vandermonde all).submatrix (ρ τ) id).det=_
    rw [Matrix.det_permute,hs]
  rw [Matrix.det_apply' (Matrix.vandermonde top),Finset.sum_mul]
  apply Finset.sum_congr rfl; intro τ _
  rw [E]; change _ = _ * (∏ i : Fin r, top (τ i)^i.val) * _; ring

theorem signed_column_positive {r h : ℕ} (top : Fin r→ℝ) (all : Fin h→ℝ)
    (ht : StrictMono top) (ha : StrictMono all)
    (ρ : (Equiv.Perm (Fin r))→Equiv.Perm (Fin h)) (hs : ∀ τ, Equiv.Perm.sign (ρ τ)=Equiv.Perm.sign τ) :
    0 < ∑ τ : Equiv.Perm (Fin r), (∏ i : Fin r,top (τ i)^i.val)*
      (Matrix.vandermonde (all ∘ ρ τ)).det := by
  rw [signed_column_sum _ _ _ hs]; exact mul_pos (sorted_vandermonde_pos _ ht) (sorted_vandermonde_pos _ ha)

#print axioms signed_column_positive
end
end KiwiLean.S0047.Slonim
