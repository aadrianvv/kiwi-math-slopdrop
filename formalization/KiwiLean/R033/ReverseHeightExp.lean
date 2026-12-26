import KiwiLean.R033.BlockHeightExp
import KiwiLean.R033.ReverseHeightSection

/-! Exponential moments of a single exposed slab under a window constraint. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem reverse_height_exp (F : FBM.{0} (1/2)) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type} [MeasurableSpace X] (V : Measure X) [IsProbabilityMeasure V]
      {l s : ℝ}, l ≤ reverseClock s 1 → ∀ {f : ℝ → ℝ}, Continuous f →
      (∀ t ∈ Icc l s, 0 ≤ f t) → ∀ (Q : PathLaw (windowKernel (exp l) (exp s)))
      (T : F.Ω × X → Q.Ω), MeasurePreserving T (F.μ.prod V) Q.μ →
      ∀ {a : ℝ}, 0 < a → ReverseHeightControl F a (fun z t => Q.X t (T z)) →
      let S := below Q.X (Icc l s) f
      (∫ z in T ⁻¹' S, exp (r * blockHeight F a z.1) ∂F.μ.prod V) / Q.μ.real S ≤ C := by
  obtain ⟨c,m,price⟩ := reverse_height_density F
  obtain ⟨C,_,cap⟩ := physical_height_price F c m
  obtain ⟨M,_,mom⟩ := blockHeight_exp_sq F r
  refine ⟨sqrt (M*C),sqrt_nonneg _,?_⟩
  intro X _ V _ l s wide f cf fp Q T pres a pos ctrl S
  let h := blockHeight F a
  let g := fun w => heightMajor c m (h w)
  have mg : Measurable g := measurable_const.mul
    (measurable_const.add ((blockHeight_meas F a).pow_const m))
  have g₂ : MemLp g 2 F.μ :=
    (memLp_two_iff_integrable_sq mg.aestronglyMeasurable).mpr (cap a pos).1
  obtain ⟨h₂,hm⟩ := mom pos
  have band (t : ℝ) (ht : t ∈ Icc l s) := And.intro (exp_le_exp.mpr ht.1) (exp_le_exp.mpr ht.2)
  have mz : MeasurableSet S := light_window_below_meas Q _
    (nonempty_Icc.mpr (reverseWindow_lt wide).le) cf
  have zp : 0 < Q.μ.real S := physical_window_mass_pos (exp_pos _)
    (exp_lt_exp.mpr (reverseWindow_lt wide)) Q _ band f fp
  apply Real.le_sqrt_of_sq_le
  refine (coupled_observable_price F.μ V (pres.measurable mz) _ zp g₂ h₂
    (fun _ => (exp_pos _).le) (price V wide cf fp Q T pres pos ctrl)).trans ?_
  exact mul_le_mul hm (cap a pos).2 (integral_nonneg (fun _ => sq_nonneg _))
    (le_trans (integral_nonneg (fun _ => sq_nonneg _)) hm)

#print axioms reverse_height_exp
end KiwiLean.R033
