import KiwiLean.R033.ReversePrefixLaw

/-! Identification of the entire cumulative history by the physically
resampled rows. The result also compares limits of different sequences. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem reverseInvariant_of_positive {γ : ∀ m, Measure (ReverseHead m)}
    [∀ m, IsProbabilityMeasure (γ m)] {hi : ℝ} {f : ℝ → ℝ}
    {μ : ProbabilityMeasure ReverseHistory}
    (inv : ∀ m : ℕ, 0 < m → prefixUpdateKernel (γ m) (reverseAccept m (Iic hi) f) ∘ₘ
      (μ : Measure ReverseHistory).map (reverseSplit m) =
        (μ : Measure ReverseHistory).map (reverseSplit m)) :
    ReverseInvariant μ γ hi f := by
  intro m
  cases m with
  | succ k => exact inv _ (Nat.succ_pos k)
  | zero =>
    have eq : prefixUpdate (reverseAccept 0 (Iic hi) f) = Prod.fst := by
      funext z
      unfold prefixUpdate
      split
      · exact Prod.ext (Subsingleton.elim _ _) rfl
      · rfl
    rw [prefixKernel_realization _ _ (reverseAccept_closed ..).measurableSet,
      eq,Measure.map_fst_prod,measure_univ,one_smul]

def reverseRestore (y : ReverseHistory) : ReverseHistory := fun j => reverseSum (suffixAt j y)

theorem reverse_restore_eq {μ : Measure ReverseHistory}
    (small : ∀ᵐ z ∂μ, Tendsto z atTop (𝓝 0)) :
    (μ.map reverseRows).map reverseRestore = μ := by
  have meas : Measurable reverseRestore :=
    Measurable.of_eval (fun j => reverseSum_suffix_measurable j)
  rw [Measure.map_map meas reverseRows_continuous.measurable]
  have inv : reverseRestore ∘ reverseRows =ᵐ[μ] id :=
    small.mono fun _ hz => funext (reverseSum_suffix hz)
  rw [Measure.map_congr inv, Measure.map_id]

theorem unique_reverse_history_limits {F : FBM.{0} (1/2)}
    {γ : ∀ m, Measure (ReverseHead m)} [∀ m, IsProbabilityMeasure (γ m)]
    {s hi : ℝ} {f : ℝ → ℝ} (std : StandardReversePrefix γ s hi) (le : s ≤ hi)
    (cf : Continuous f) (fp : ∀ t ∈ Iic hi, 0 ≤ f t)
    {P Q : ℕ → ProbabilityMeasure ReverseHistory} {μ ν : ProbabilityMeasure ReverseHistory}
    (p : ExpandingReverseWindows F P s f) (q : ExpandingReverseWindows F Q s f)
    (u : Tendsto P atTop (𝓝 μ)) (v : Tendsto Q atTop (𝓝 ν))
    (i : ReverseInvariant μ γ hi f) (j : ReverseInvariant ν γ hi f) :
    μ = ν := by
  have sm := reverse_history_small_ae p u
  have sn := reverse_history_small_ae q v
  let M := (μ : Measure ReverseHistory).map reverseRows
  let N := (ν : Measure ReverseHistory).map reverseRows
  let : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff reverseRows_continuous.measurable.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure N :=
    (Measure.isProbabilityMeasure_map_iff reverseRows_continuous.measurable.aemeasurable).mpr inferInstance
  have eq : M = N := by
    refine unique_reverse_tail_limits (Y := C(ℝ,ℝ)) F M N γ
      (fun m => reverseRowAccept m (Iic hi) f)
      (fun m => reverseRowAccept_meas m (Iic hi) f)
      (fun m => reverse_split_to_row sm (γ m) (Iic hi) f (i m))
      (fun m => reverse_split_to_row sn (γ m) (Iic hi) f (j m)) ?_
    intro n
    exact ⟨n+1,Nat.le_succ _,reverse_joint_cut std le cf fp (Nat.succ_pos _)
      (reverse_joint_tail_limit p u _) (reverse_joint_tail_limit q v _)⟩
  apply Subtype.ext
  exact (reverse_restore_eq sm).symm.trans
    ((congrArg (Measure.map reverseRestore) eq).trans (reverse_restore_eq sn))

#print axioms unique_reverse_history_limits
end KiwiLean.R033
