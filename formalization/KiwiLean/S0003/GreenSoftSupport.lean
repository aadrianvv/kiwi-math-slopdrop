import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

namespace KiwiLean.S0003
open scoped BigOperators RealInnerProductSpace
open Real Set
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def softSupport (t : ℝ) (v : ι → ℝ) : ℝ :=
  t*Real.log (∑ i, Real.exp (v i/t))

theorem softSupport_sum_pos (t : ℝ) (v : ι → ℝ) : 0 < ∑ i, Real.exp (v i/t) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (Real.exp_pos _).trans_le (Finset.single_le_sum (fun j _ => (Real.exp_pos (v j/t)).le) (Finset.mem_univ i))

omit [Nonempty ι] in
theorem softSupport_lower (t : ℝ) (v : ι → ℝ) (ht : 0 < t) (i : ι) : v i ≤ softSupport t v := by
  classical
  have H := Real.log_le_log (Real.exp_pos (v i/t))
    (Finset.single_le_sum (fun j _ => (Real.exp_pos (v j/t)).le) (Finset.mem_univ i))
  rw [Real.log_exp] at H
  unfold softSupport
  exact ((div_le_iff₀ ht).mp H).trans_eq (mul_comm _ _)

theorem softSupport_upper (t : ℝ) (v : ι → ℝ) (M : ℝ) (ht : 0 < t)
    (bound : ∀ i, v i ≤ M) : softSupport t v ≤ M+t*Real.log (Fintype.card ι) := by
  have H : (∑ i, Real.exp (v i/t)) ≤ (Fintype.card ι:ℝ)*Real.exp (M/t) := by
    calc
      _ ≤ ∑ _ : ι, Real.exp (M/t) := by
        apply Finset.sum_le_sum
        intro i _; exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (bound i) ht.le)
      _ = _ := by simp
  have hp : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have L := Real.log_le_log (softSupport_sum_pos t v) H
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp] at L
  unfold softSupport
  have T := mul_le_mul_of_nonneg_left L ht.le
  have E : t*(Real.log (Fintype.card ι) + M/t) = M+t*Real.log (Fintype.card ι) := by
    field_simp [ht.ne']
    ring
  exact T.trans_eq E

/-- The smoothing changes no Lipschitz constant: pointwise additive comparison
is paid exactly once, regardless of the number of input vectors. -/
theorem softSupport_additive_comparison (t B : ℝ) (v w : ι → ℝ) (ht : 0 < t)
    (bound : ∀ i, v i ≤ w i+B) : softSupport t v ≤ softSupport t w+B := by
  have H : (∑ i, Real.exp (v i/t)) ≤ Real.exp (B/t)*(∑ i, Real.exp (w i/t)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (w i+B)/t := div_le_div_of_nonneg_right (bound i) ht.le
      _ = _ := by ring
  have L := Real.log_le_log (softSupport_sum_pos t v) H
  rw [Real.log_mul (Real.exp_pos _).ne' (softSupport_sum_pos t w).ne',Real.log_exp] at L
  have T := mul_le_mul_of_nonneg_left L ht.le
  unfold softSupport
  have E : t*(B/t+Real.log (∑ i, Real.exp (w i/t))) = t*Real.log (∑ i, Real.exp (w i/t))+B := by
    field_simp [ht.ne']
    ring
  exact T.trans_eq E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def softVectorSupport (t : ℝ) (Y : ι → E) (x : E) := softSupport t (fun i => ⟪x,Y i⟫)

theorem softVectorSupport_lipschitz (t B : ℝ) (Y : ι → E) (ht : 0<t)
    (bound : ∀ i, ‖Y i‖ ≤ B) (x y : E) :
    |softVectorSupport t Y x-softVectorSupport t Y y| ≤ B*‖x-y‖ := by
  have one (a b : E) (i : ι) : ⟪a,Y i⟫ ≤ ⟪b,Y i⟫+B*‖a-b‖ := by
    have H := abs_real_inner_le_norm (a-b) (Y i)
    rw [inner_sub_left] at H
    have K := (le_abs_self _).trans (H.trans (mul_le_mul_of_nonneg_left (bound i) (norm_nonneg _)))
    linarith
  have A := softSupport_additive_comparison t (B*‖x-y‖) (fun i=>⟪x,Y i⟫) (fun i=>⟪y,Y i⟫) ht (one x y)
  have C := softSupport_additive_comparison t (B*‖y-x‖) (fun i=>⟪y,Y i⟫) (fun i=>⟪x,Y i⟫) ht (one y x)
  rw [norm_sub_rev] at C
  unfold softVectorSupport
  rw [abs_le]
  constructor <;> linarith

/-- The derivative is a convex combination of the original linear reads. -/
theorem softVectorSupport_fderiv (t : ℝ) (Y : ι → E) (ht : 0<t) (x : E) :
    HasFDerivAt (softVectorSupport t Y)
      (∑ i, (Real.exp (⟪x,Y i⟫/t)/(∑ j, Real.exp (⟪x,Y j⟫/t))) • innerSL ℝ (Y i)) x := by
  let w (i : ι) := Real.exp (⟪x,Y i⟫/t)
  let Z := ∑ i, w i
  have hZ : 0 < Z := softSupport_sum_pos t (fun i=>⟪x,Y i⟫)
  have L (i : ι) : HasFDerivAt (fun z : E => ⟪z,Y i⟫/t) (t⁻¹ • innerSL ℝ (Y i)) x := by
    have V : HasFDerivAt (fun z : E => ⟪z,Y i⟫) (innerSL ℝ (Y i)) x := by
      convert (innerSL ℝ (Y i)).hasFDerivAt using 1
      funext z
      exact real_inner_comm _ _
    simpa only [div_eq_mul_inv,mul_comm] using V.const_mul t⁻¹
  have H (i : ι) := (L i).exp
  have S : HasFDerivAt (fun z : E => ∑ i, Real.exp (⟪z,Y i⟫/t))
      (∑ i, w i • (t⁻¹ • innerSL ℝ (Y i))) x := HasFDerivAt.fun_sum fun i _=> H i
  have G := (S.log hZ.ne').const_mul t
  change HasFDerivAt (fun z : E => t*Real.log (∑ i, Real.exp (⟪z,Y i⟫/t)))
      (∑ i, (w i/Z) • innerSL ℝ (Y i)) x
  convert G using 1
  ext z
  simp only [sum_apply,smul_apply,smul_eq_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [ht.ne',hZ.ne']
  ring

theorem softVectorSupport_gradient_bound (t B : ℝ) (Y : ι → E) (ht : 0<t) (x : E)
    (bound : ∀ i, ‖Y i‖ ≤ B) : ‖fderiv ℝ (softVectorSupport t Y) x‖ ≤ B := by
  rw [(softVectorSupport_fderiv t Y ht x).fderiv]
  let w (i : ι) := Real.exp (⟪x,Y i⟫/t)
  let Z := ∑ i,w i
  have hZ : 0 < Z := softSupport_sum_pos t (fun i=>⟪x,Y i⟫)
  change ‖∑ i, (w i/Z) • innerSL ℝ (Y i)‖ ≤ B
  calc
    _ ≤ ∑ i, ‖(w i/Z) • innerSL ℝ (Y i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (w i/Z)*B := by
      apply Finset.sum_le_sum
      intro i _
      have hp : 0 ≤ w i/Z := div_nonneg (Real.exp_pos _).le hZ.le
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,innerSL_apply_norm]
      exact mul_le_mul_of_nonneg_left (bound i) hp
    _ = B := by
      rw [←Finset.sum_mul,←Finset.sum_div]
      change (Z/Z)*B=B
      rw [div_self hZ.ne',one_mul]

#print axioms softSupport_lower
#print axioms softSupport_upper
#print axioms softVectorSupport_lipschitz
#print axioms softVectorSupport_gradient_bound
end
end KiwiLean.S0003
