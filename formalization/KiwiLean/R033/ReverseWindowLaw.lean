import KiwiLean.R033.ReverseWindowChain

/-! The top cumulative path is exactly the Kac reference window, even
when the last reversed slab was clipped at an arbitrary frequency. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem reverseWindow_band {l s : ℝ} (wide : l ≤ reverseClock s 1) : 2*exp l ≤ exp s := by
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr wide) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact reverseClock_wide le_rfl (by decide)

theorem reverseWindow_lt {l s : ℝ} (wide : l ≤ reverseClock s 1) : l < s := by
  have B := reverseClock_step s 0
  simp only [reverseClock,Nat.cast_zero,zero_mul,sub_zero] at B
  exact wide.trans_lt B

theorem reverseWindow_Kpos {l s : ℝ} {K : ℕ} (wide : l ≤ reverseClock s 1)
    (cover : reverseClock s K ≤ l) : 0 < K := by
  by_contra! h
  have eq := Nat.eq_zero_of_le_zero h
  rw [eq,show reverseClock s 0 = s by simp [reverseClock]] at cover
  exact (reverseWindow_lt wide).not_ge cover

theorem reverseWindow_law (F : FBM.{0} (1/2)) {l s : ℝ} {K : ℕ}
    (wide : l ≤ reverseClock s 1) (cover : reverseClock s K ≤ l) :
    ∃ Q : PathLaw (windowKernel (exp l) (exp s)), ∃ T : (Fin K → F.Ω) → Q.Ω,
      MeasurePreserving T (reverseWindowMeasure F K) Q.μ ∧
        ∀ w t, Q.X t (T w) = reverseWindowHistory F l s K w 0 t := by
  have a : reverseLevel l s K = exp l := by rw [reverseLevel,max_eq_left cover]
  have b : reverseLevel l s 0 = exp s := by
    rw [reverseLevel,show reverseClock s 0 = s by simp [reverseClock],
      max_eq_right (reverseWindow_lt wide).le]
  rw [← a,← b]
  obtain ⟨Q,T,p,read⟩ := reverse_chain_law (d := reverseLevel l s)
    (reverseSlab F l s) (reverseWindow_Kpos wide cover)
  let Z := fun (w : Fin K → F.Ω) (i : Fin K) => (reverseSlab F l s i.val).path (w i)
  have pres : MeasurePreserving Z (reverseWindowMeasure F K)
      (reverseChain (d := reverseLevel l s) (reverseSlab F l s) K) :=
    measurePreserving_pi (fun _ => F.μ) (fun i : Fin K => (reverseSlab F l s i.val).rowMeasure)
      (fun i => ⟨(reverseSlab F l s i.val).path_meas,rfl⟩)
  refine ⟨Q,T ∘ Z,p.comp pres,fun w t => ?_⟩
  rw [Function.comp_apply,read,reverseWindowHistory_zero]
  rfl

theorem reverseWindow_mass (F : FBM.{0} (1/2)) {l s : ℝ} {K : ℕ}
    (wide : l ≤ reverseClock s 1) (cover : reverseClock s K ≤ l)
    {f : ℝ → ℝ} (cf : Continuous f) (fp : ∀ t ∈ Icc l s, 0 ≤ f t) :
    0 < (reverseWindowMeasure F K).real (reverseWindowEvent F l s K f) := by
  obtain ⟨Q,T,p,read⟩ := reverseWindow_law F wide cover
  have band (t : ℝ) (ht : t ∈ Icc l s) := And.intro (exp_le_exp.mpr ht.1) (exp_le_exp.mpr ht.2)
  have ne := nonempty_Icc.mpr (reverseWindow_lt wide).le
  have E : reverseWindowEvent F l s K f = T ⁻¹' below Q.X (Icc l s) f := by
    ext z
    simp only [reverseWindowEvent,historyTest,Set.mem_preimage,Set.mem_ofPred_eq,below,read]
  rw [E,below,measureReal_def,p.measure_preimage (light_window_below_meas Q _ ne cf).nullMeasurableSet]
  exact physical_window_mass_pos (exp_pos _) (exp_lt_exp.mpr (reverseWindow_lt wide))
    Q _ band f fp

#print axioms reverseWindow_law
#print axioms reverseWindow_mass
end KiwiLean.R033
