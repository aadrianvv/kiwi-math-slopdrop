import KiwiLean.R007.OrdinaryLocalWhiteMoment
import KiwiLean.R007.OrdinaryMacroCommonDirection

/-! A prefix of the logarithmic cells is split in half recursively.
Each upper half lies in a single unit of log time. Its first moment
can therefore be charged at the original wall probability uniformly
in the position of the retained exit cutoff. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal
open KiwiLean.R007.Switch.Low KiwiLean.R007.BlockFourier
open scoped ENNReal RealInnerProductSpace

theorem finite_cell_log_support {l n : ℕ} (a : ℕ → ℝ) :
    sheetSupported (Ioc (log ((l : ℝ)+1)) (log ((n : ℝ)+1)))
      (finiteCellLoad (Finset.Ico (l+1) (n+1)) a) := by
  let s := Finset.Ico (l+1) (n+1)
  have row (i : ℕ) : ⇑(a i • logCell i) =ᵐ[volume] fun x => a i * cellFun i x := by
    filter_upwards [Lp.coeFn_smul (a i) (logCell i),logCell_ae i] with x p q
    exact p.trans (congrArg (a i * ·) q)
  filter_upwards [Lp.coeFn_finsetSum s (fun i => a i • logCell i),ae_all_iff.mpr row] with x e r out
  change (∑ i ∈ s, a i • logCell i) x = 0
  rw [e,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨il,in'⟩ := Finset.mem_Ico.mp hi
  have no : exp x ∉ Ioc (i : ℝ) ((i : ℝ)+1) := by
    rintro ⟨lo,up⟩
    apply out
    have low : (l : ℝ)+1 ≤ i := by exact_mod_cast il
    have high : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp in'
    exact ⟨(log_lt_iff_lt_exp (by positivity)).mpr (low.trans_lt lo),
      (le_log_iff_exp_le (by positivity)).mpr (up.trans (add_le_add_left high _))⟩
  rw [r i,cellFun,ite_eq_right no,mul_zero]

theorem finite_cell_partial_norm {l n : ℕ} {a : ℕ → ℝ}
    (bound : ∀ i ∈ Finset.Ico 1 (n+1), |a i| ≤ 2) :
    ‖finiteCellLoad (Finset.Ico (l+1) (n+1)) a‖ ≤ 2 * sqrt (n : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * sqrt (n : ℝ))).mp
  rw [finite_cell_energy,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _i ∈ Finset.Ico (l+1) (n+1), (2 : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨il,up⟩ := Finset.mem_Ico.mp hi
      have b := bound i (Finset.mem_Ico.mpr ⟨by omega,up⟩)
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mpr b
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show n+1-(l+1) ≤ n by omega))
        (sq_nonneg _)

theorem white_half_budget {l n : ℕ} (half : 2*l ≤ n) :
    8 * sqrt (l : ℝ) + 2 * sqrt (n : ℝ) ≤ 8 * sqrt (n : ℝ) := by
  have h : (2 : ℝ) * l ≤ n := by exact_mod_cast half
  have r : 4 * sqrt (l : ℝ) ≤ 3 * sqrt (n : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity : 0 ≤ 3 * sqrt (n : ℝ))).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [h,Nat.cast_nonneg (α := ℝ) n]
  linarith only [r]

theorem retained_white_add {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (A : Set Ω) (u v : Driving) :
    (∫ z, |J (u+v) z| ∂P.restrict A) ≤
      (∫ z, |J u z| ∂P.restrict A) + ∫ z, |J v z| ∂P.restrict A := by
  have I (p : Driving) : Integrable (fun z => |J p z|) (P.restrict A) :=
    ((Lp.memLp (J p)).integrable (by norm_num)).abs.restrict
  rw [← integral_add (I u) (I v)]
  apply integral_mono_ae (I _) ((I u).add (I v))
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (J u) (J v))] with z eq
  rw [map_add,eq,Pi.add_apply]
  exact abs_add_le _ _

theorem retained_white_prefix {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {ι : Type} [Countable ι] (t h : ι → ℝ),
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      ∀ (a : ℕ → ℝ) (n : ℕ), log ((n : ℝ)+1) ≤ T →
      (∀ i ∈ Finset.Ico 1 (n+1), |a i| ≤ 2) →
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      (∫ z, |J (finiteCellLoad (Finset.Ico 1 (n+1)) a) z| ∂P.restrict A) ≤
        P.real A * C * sqrt (n : ℝ) := by
  obtain ⟨B,b0,S⟩ := retained_local_white_moment law
  refine ⟨B * 8,by positivity,?_⟩
  intro T ι _ t h time times levels a n
  let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro len bound
    by_cases zero : n = 0
    · subst n
      simp only [finiteCellLoad,zero_add,Finset.Ico_self,Finset.sum_empty,map_zero,
        Nat.cast_zero,sqrt_zero,mul_zero]
      apply le_of_eq
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 P)] with z hz
      rw [hz,Pi.zero_apply,abs_zero]
    let l := n/2
    have lt : l < n := by unfold l; omega
    let u := finiteCellLoad (Finset.Ico 1 (l+1)) a
    let v := finiteCellLoad (Finset.Ico (l+1) (n+1)) a
    have split : finiteCellLoad (Finset.Ico 1 (n+1)) a = u+v :=
      (Finset.sum_Ico_consecutive (fun i => a i • logCell i)
        (show 1 ≤ l+1 by omega) (show l+1 ≤ n+1 by omega)).symm
    have W : 0 ≤ log ((l : ℝ)+1) ∧ log ((l : ℝ)+1) ≤ log ((n : ℝ)+1) ∧
        log ((n : ℝ)+1) ≤ log ((l : ℝ)+1)+1 := by
      have g := log_dyadic_window (l+1) (n-l) (by omega) (by unfold l; omega)
      have e : ((l+1 : ℕ) : ℝ)+(n-l : ℕ) = (n : ℝ)+1 := by
        exact_mod_cast (show l+1+(n-l) = n+1 by omega)
      rw [e,Nat.cast_succ] at g
      exact g
    have left := ih l lt (W.2.1.trans len) (fun i hi => bound i
      (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,lt_of_lt_of_le
        (Finset.mem_Ico.mp hi).2 (Nat.succ_le_succ lt.le)⟩))
    have top := S time W.1 W.2.1 len W.2.2 t h v times levels (finite_cell_log_support a)
    have pos : 0 ≤ P.real A * B := mul_nonneg measureReal_nonneg b0
    have right := top.trans (mul_le_mul_of_nonneg_left (finite_cell_partial_norm bound) pos)
    rw [split]
    apply (retained_white_add J A u v).trans
    apply (add_le_add left right).trans
    have budget := mul_le_mul_of_nonneg_left (white_half_budget (l := l) (n := n)
      (by unfold l; omega)) pos
    dsimp only [A] at budget
    linarith only [budget]

#print axioms finite_cell_log_support
#print axioms retained_white_prefix
end KiwiLean.R007.Gaussian
