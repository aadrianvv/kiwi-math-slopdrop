import KiwiLean.R007.OrdinaryFullExitApproximation
import KiwiLean.R007.MacroStencilEnergy

/-! All late oscillations of the untruncated thermal experiment
are oscillations of one compact threshold curve. The omitted scalar
cancels exactly. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.Switch.Low KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

theorem unscaled_log_cell_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (L d : ℕ) :
    MeasurePreserving (fun z i => J (logCell (L+i.val)) z) P (normalCells (fun _ => 1) d) := by
  let u := fun i : Fin d => logCell (L+i.val)
  have gram (i j : Fin d) : ⟪u i,u j⟫ = (if i = j then (1 : ℝ) else 0) := by
    simp only [u,logCell_inner,Nat.add_right_inj,Fin.val_inj]
  have I : iIndepFun (fun (i : Fin d) z => J (u i) z) P :=
    (eval_gaussian law u).iIndepFun_of_covariance_eq_zero (fun i j ne => by
      rw [eval_cov law,gram,ite_eq_right ne])
  have laws (i : Fin d) : HasLaw (fun z => J (u i) z) (gaussianReal 0 1) P := by
    have V : ‖u i‖₊^2 = 1 := by
      apply NNReal.coe_injective
      change ‖u i‖^2 = (1 : ℝ)
      rw [← real_inner_self_eq_norm_sq,gram,ite_eq_left rfl]
    simpa only [V] using law (u i)
  exact (I.hasLaw_pi laws).measurePreserving (Measurable.of_eval (fun _ => eval_meas J _))

theorem unscaled_log_cell_cap {N L : ℕ} (p : 0 < L) (le : L ≤ N)
    {R : ℕ} (near : exp (-(R : ℝ)) * N ≤ L) (i : Fin (N-L)) :
    sheetSupported (capSupport (log N) R) (logCell (L+i.val)) := by
  have lp : 0 < (L : ℝ) := by exact_mod_cast p
  have np : 0 < (N : ℝ) := by exact_mod_cast p.trans_le le
  have right : (L : ℝ) + i.val + 1 ≤ N := by
    exact_mod_cast (show L + i.val + 1 ≤ N by omega)
  filter_upwards [logCell_ae (L+i.val)] with x e out
  have low : exp (log N - (R : ℝ)) ≤ L := by
    rw [sub_eq_add_neg,exp_add,exp_log np,mul_comm]
    exact near
  have no : exp x ∉ Ioc ((L+i.val : ℕ) : ℝ) (((L+i.val : ℕ) : ℝ)+1) := by
    rintro ⟨hl,hr⟩
    rw [Nat.cast_add] at hl hr
    apply out
    apply Or.inr
    exact ⟨exp_lt_exp.mp ((low.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans_lt hl),
      (le_log_iff_exp_le np).mpr (hr.trans right)⟩
  rw [e,cellFun,ite_eq_right no]

theorem ordinary_exit_read_curve {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (r : Bool) (m : ℕ) (M a : ℝ) (k : ℕ) (z : Ω) :
    let N := m+1
    let L := ⌈a * (N : ℝ)⌉₊
    let w := fun i => ordinaryExitCoeff r m M (L+i)
    let X := fun i : Fin (N-L) => J (logCell (L+i.val)) z
    ordinaryExitRead J r m M a k z = thresholdCurve L w X k / sqrt ((m : ℝ)+1) := by
  intro N L w X
  rw [ordinaryExitRead,exitRetainedIndices,Finset.sum_Ico_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  simp only [thresholdCurve,linearCellTotal,w,X,ordinaryExitWeight,rowWeight,L,N,add_comm]

theorem ordinary_full_exit_increment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (r : Bool) (m : ℕ) (M : ℝ)
    {a : ℝ} (ap : 0 < a) (au : a ≤ 1) {k l : ℕ} (kl : k ≤ l)
    (late : a * ((m : ℝ)+1) ≤ k) (z : Ω) :
    let N := m+1
    let L := ⌈a * (N : ℝ)⌉₊
    let w := fun i => ordinaryExitCoeff r m M (L+i)
    let X := thresholdCurve L w (fun i : Fin (N-L) => J (logCell (L+i.val)) z)
    ordinaryFullExitRead J r m M l z - ordinaryFullExitRead J r m M k z =
      (X l - X k) / sqrt (N : ℝ) := by
  intro N L w X
  have high := late.trans (show (k : ℝ) ≤ l by exact_mod_cast kl)
  rw [ordinary_full_exit_split J r m M ap au high,ordinary_full_exit_split J r m M ap au late,
    add_sub_add_left_eq_sub,ordinary_exit_read_curve,ordinary_exit_read_curve,← sub_div]
  simp only [N,L,w,X,Nat.cast_succ]

theorem ordinary_exit_energy_bound {N L : ℕ} (np : 0 < N) {a : ℝ} (ap : 0 < a)
    (lo : a * N ≤ L) :
    (N : ℝ) * (((1/(L : ℝ))*2*sqrt ((N-L : ℕ) : ℝ))^2 * normalMoment 2) ≤
      (2/a)^2 * normalMoment 2 := by
  have n0 : 0 < (N : ℝ) := by exact_mod_cast np
  have lp : 0 < (L : ℝ) := (mul_pos ap n0).trans_le lo
  have top : ((N-L : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N L
  have moment : 0 ≤ normalMoment 2 := integral_nonneg (fun _ => by positivity)
  have size : (N : ℝ) * (1/L) * 2 ≤ 2/a := by
    rw [mul_one_div]
    apply (le_div_iff₀ ap).mpr
    field_simp [lp.ne']
    linarith only [lo]
  rw [← mul_assoc,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ moment
  calc
    _ ≤ (N : ℝ) * (((1/(L : ℝ))*2)^2 * N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left top (sq_nonneg _)) n0.le
    _ = ((N : ℝ) * (1/L) * 2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) size 2

#print axioms ordinary_full_exit_increment
#print axioms ordinary_exit_energy_bound
end KiwiLean.R007.Gaussian
