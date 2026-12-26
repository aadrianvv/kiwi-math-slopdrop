import KiwiLean.R033.ReverseWindowLaw
import KiwiLean.R033.ReverseWindowHeight
import KiwiLean.R033.ConditionalBlockSection
import KiwiLean.R033.HeightPolynomial
import KiwiLean.R033.ObservablePrice

/-! Uniform conditional first moment of the primitive height of any
one clipped slab. The section estimate applies before the block is
integrated out and is relative to the full survival probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def ReverseHeightControl (F : FBM (1/2)) {X : Type} (a : ℝ) (Y : F.Ω × X → ℝ → ℝ) :=
  ∀ (x : X) (v u : F.Ω) (t : ℝ), Y (u,x) t - Y (v,x) t ≤
    (sqrt 2 * blockHeight F a v + sqrt 2 * blockHeight F a u) * exp (-(1/2:ℝ)*|t-log a|)

theorem reverse_height_density (F : FBM.{0} (1/2)) :
    ∃ c : ℝ, ∃ m : ℕ, ∀ {X : Type} [MeasurableSpace X] (V : Measure X) [IsProbabilityMeasure V]
      {l s : ℝ}, l ≤ reverseClock s 1 → ∀ {f : ℝ → ℝ}, Continuous f →
      (∀ t ∈ Icc l s, 0 ≤ f t) → ∀ (Q : PathLaw (windowKernel (exp l) (exp s)))
      (T : F.Ω × X → Q.Ω), MeasurePreserving T (F.μ.prod V) Q.μ →
      ∀ {a : ℝ}, 0 < a → ReverseHeightControl F a (fun z t => Q.X t (T z)) →
      ∀ v : F.Ω, V.real (Prod.mk v ⁻¹' (T ⁻¹' below Q.X (Icc l s) f)) ≤
        Q.μ.real (below Q.X (Icc l s) f) * heightMajor c m (blockHeight F a v) := by
  obtain ⟨K,A,kp,ap,price⟩ := conditional_kac_block_section (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨D,d,Dp,dp,fresh⟩ := uniform_fresh_height F
  let R := sqrt 2 * D
  have rp : 0 ≤ R := mul_nonneg (sqrt_nonneg _) Dp
  let b := (1 + sqrt 2 + R)^⌈K⌉₊
  refine ⟨A*b/d,⌈K⌉₊,?_⟩
  intro X _ V _ l s wide f cf fp Q T pres a pos ctrl v
  let H := fun u => sqrt 2 * blockHeight F a u
  have hn (u) : 0 ≤ H u := mul_nonneg (sqrt_nonneg _) (blockHeight_nonneg ..)
  have he : {u | H u ≤ R} = {u | blockHeight F a u ≤ D} := by
    ext x
    exact mul_le_mul_iff_right₀ (sqrt_pos_of_pos (by norm_num : (0:ℝ) < 2))
  have band (t : ℝ) (ht : t ∈ Icc l s) := And.intro (exp_le_exp.mpr ht.1) (exp_le_exp.mpr ht.2)
  have B := price (exp_pos _) (reverseWindow_band wide) Q _ (nonempty_Icc.mpr
    (reverseWindow_lt wide).le) f cf band fp V F.μ (T ∘ Prod.swap)
      (pres.comp Measure.measurePreserving_swap) H (log a) hn (fun x z u t _ => ctrl x z u t) rp v
  rw [he,fresh pos] at B
  have M := height_power_major kp rp (blockHeight_nonneg F a v)
  apply (mul_le_mul_iff_left₀ dp).mp
  refine B.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left M ap.le) measureReal_nonneg).trans_eq ?_)
  unfold heightMajor b
  field_simp

#print axioms reverse_height_density
end KiwiLean.R033
