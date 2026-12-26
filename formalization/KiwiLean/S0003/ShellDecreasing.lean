import KiwiLean.S0003.ShellDerivative
import KiwiLean.S0003.RadialODE

/-! The regularized Newtonian shell is largest at the origin. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement

variable {d : ℕ} (i : Fin d) {a : ℝ} (ap : 0 < a)

lemma norm_off_axis {j : Fin d} (e : j ≠ i) (r t : ℝ) :
    ‖r • axis i + t • axis j‖ = ‖√(r^2+t^2) • axis i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have H : (r • axis i) j = 0 := by simp [axis,e]
  rw [axis_sq,H,mul_zero,add_zero,norm_smul,norm_smul,axis_unit,mul_one,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,sq_sqrt (by positivity)]

variable [NeZero d]
include ap

lemma along_axis (r : ℝ) :
    HasDerivAt (fun t => shell a (t • axis i)) (shell₁ i a (r • axis i)) r := by
  simpa only [zero_add] using shell_deriv i ap 0 r

lemma along_axis₂ (r : ℝ) :
    HasDerivAt (fun t => shell₁ i a (t • axis i)) (shell₂ i a (r • axis i)) r := by
  simpa only [zero_add] using shell_deriv₂ i ap 0 r

lemma off_axis {j : Fin d} (e : j ≠ i) {r : ℝ} (rp : 0 < r) :
    shell₂ j a (r • axis i) = shell₁ i a (r • axis i) / r := by
  refine transverse (along_axis i ap) (along_axis₂ i ap) rp
    (u := fun t => shell a (r • axis i + t • axis j)) ?_
    (shell_deriv j ap (r • axis i)) ?_
  · exact fun t => radial ap (norm_off_axis i e r t)
  simpa only [zero_smul,add_zero] using shell_deriv₂ j ap (r • axis i) 0

lemma shell_decreasing (hd : 3 ≤ d) :
    AntitoneOn (fun t : ℝ => shell a (t • axis i)) (Ici 0) := by
  refine radial_decreasing (along_axis i ap) (along_axis₂ i ap) (d-1) (by omega) ?_
  intro r rp
  let G := shell₁ i a (r • axis i) / r
  let H := shell₂ i a (r • axis i)
  have D (j : Fin d) : shell₂ j a (r • axis i) = (if j = i then H-G else 0) + G := by
    split_ifs with h
    · subst j
      exact (sub_add_cancel _ _).symm
    rw [zero_add,off_axis i ap h rp]
  have L := shell_laplace ap hd (r • axis i)
  simp_rw [D] at L
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at L
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  change H + _ * G ≤ 0
  linarith

omit [NeZero d] in
lemma shell_bound (hd : 3 ≤ d) (x : Space d) : shell a x ≤ 1 := by
  let _ : NeZero d := ⟨by omega⟩
  let j : Fin d := ⟨0,by omega⟩
  have E : shell a x = shell a (‖x‖ • axis j) := by
    exact radial ap (by rw [norm_smul,axis_unit,mul_one,Real.norm_eq_abs,abs_norm])
  rw [E]
  have H := shell_decreasing j ap hd (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
    (show ‖x‖ ∈ Ici 0 from norm_nonneg _) (norm_nonneg _)
  simp only [zero_smul] at H
  refine H.trans ?_
  have S : shell a (0 : Space d) = (1+a) ^ power d := by
    simp [shell,kernel]
  rw [S]
  exact rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by
      unfold power
      have T : (3:ℝ) ≤ d := by exact_mod_cast hd
      linarith)

end Newton
end KiwiLean.S0003
