import KiwiLean.S0003.ShellDecreasing
import KiwiLean.S0003.RadialBarrier

/-! A uniform interior estimate on the regularized shell. The
Laplacian is bounded below by minus a multiple of the
regularization on each compact subball. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement

variable {d : ℕ} {a R : ℝ} (hd : 3 ≤ d) (ap : 0 < a) (Ru : R < 1)

def lapCoeff (d : ℕ) (R : ℝ) :=
  2 * d * (-power d) * ((1-R)^2) ^ (power d - 2)

include hd Ru

omit Ru in
lemma lapCoeff_nonneg : 0 ≤ lapCoeff d R := by
  have H : (3:ℝ) ≤ d := by exact_mod_cast hd
  have P : 0 ≤ -power d := by unfold power; linarith
  unfold lapCoeff
  exact mul_nonneg (mul_nonneg (by positivity) P) (rpow_nonneg (sq_nonneg _) _)

include ap

lemma laplace_lower (v : Space d) (H : 1-R ≤ ‖v‖) :
    -(lapCoeff d R * a) ≤ ∑ i, k₂ i a v := by
  have p : power d ≤ 0 := by
    unfold power
    have T : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have q : 0 < ‖v‖^2 + a := by positivity
  have E : (‖v‖^2+a)^(power d-1) =
      (‖v‖^2+a)^(power d-2)*(‖v‖^2+a) := by
    rw [show power d-1 = power d-2+1 by ring,rpow_add_one q.ne']
  have B := rpow_le_rpow_of_nonpos (pow_pos (sub_pos.mpr Ru) 2)
    ((pow_le_pow_left₀ (sub_nonneg.mpr Ru.le) H 2).trans (le_add_of_nonneg_right ap.le))
    (show power d-2 ≤ 0 by linarith)
  have W := mul_le_mul_of_nonpos_left B (show 2 * d * power d * a ≤ 0 from
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) p) ap.le)
  unfold lapCoeff
  simp only [k₂,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq,E]
  refine le_trans (le_of_eq ?_) (W.trans (le_of_eq ?_))
  · ring
  unfold power
  ring

lemma shell_laplace_lower (x : Space d) (H : ‖x‖ ≤ R) :
    -(lapCoeff d R * a) ≤ ∑ i, shell₂ i a x := by
  let _ : NeZero d := ⟨by omega⟩
  have C (i : Fin d) : Continuous (fun θ : Direction d => k₂ i a (x-θ.val)) :=
    (k₂_cont i ap).comp (f := fun θ : Direction d => x-θ.val)
      (continuous_const.sub continuous_subtype_val)
  have I (i : Fin d) : Integrable (fun θ : Direction d => k₂ i a (x-θ.val)) (uniform d) :=
    integrableOn_univ.mp ((C i).continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  unfold shell₂
  rw [← integral_finsetSum _ (fun i _ => I i)]
  have J (θ : Direction d) : 1-R ≤ ‖x-θ.val‖ := by
    rw [norm_sub_rev]
    have K := norm_sub_norm_le θ.val x
    rw [norm_eq_of_mem_sphere] at K
    linarith
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (integrable_const _) (integrable_finsetSum _ fun i _ => I i)
      (fun θ => laplace_lower hd ap Ru _ (J θ))

lemma shell_interior (x : Space d) (e : ‖x‖ = R) :
    (1+a) ^ power d - (lapCoeff d R * a) * R^2 ≤ shell a x := by
  let _ : NeZero d := ⟨by omega⟩
  let i : Fin d := ⟨0,by omega⟩
  have H : 0 ≤ R := e ▸ norm_nonneg x
  have U (r : ℝ) (rp : r ∈ Ioo (0:ℝ) R) :
      -(lapCoeff d R * a) ≤ shell₂ i a (r • axis i) +
        ((d-1:ℕ):ℝ) * (shell₁ i a (r • axis i) / r) := by
    let G := shell₁ i a (r • axis i) / r
    let F := shell₂ i a (r • axis i)
    have D (j : Fin d) : shell₂ j a (r • axis i) = (if j = i then F-G else 0) + G := by
      split_ifs with h
      · subst j
        exact (sub_add_cancel _ _).symm
      rw [zero_add,off_axis i ap h rp.1]
    have L := shell_laplace_lower hd ap Ru (r • axis i)
      (by rw [norm_smul,axis_unit,mul_one,Real.norm_eq_abs,abs_of_pos rp.1];exact rp.2.le)
    simp_rw [D] at L
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at L
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    change _ ≤ F + _ * G
    linarith
  have V := radial_lower (along_axis i ap) (along_axis₂ i ap) (d-1) (by omega) H
    (mul_nonneg (lapCoeff_nonneg hd) ap.le) U
  have E : shell a (R • axis i) = shell a x :=
    radial ap (by rw [norm_smul,axis_unit,mul_one,Real.norm_eq_abs,abs_of_nonneg H,e])
  have S : shell a (0 : Space d) = (1+a) ^ power d := by simp [shell,kernel]
  simpa only [zero_smul,E,S] using V

end Newton
end KiwiLean.S0003
