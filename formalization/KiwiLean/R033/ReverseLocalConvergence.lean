import KiwiLean.R033.LocalReverseWindows

/-! Common Gaussian resampling identifies the full history law even
when the finite left endpoint carries a second, receding wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem reverse_local_cuts {F : FBM.{0} (1/2)}
    {γ : ∀ m, Measure (ReverseHead m)} [∀ m, IsProbabilityMeasure (γ m)]
    {s hi : ℝ} {f : ℝ → ℝ} (std : StandardReversePrefix γ s hi) (le : s ≤ hi)
    (cf : Continuous f) (fp : ∀ t ∈ Iic hi, 0 ≤ f t)
    {P Q : ℕ → ProbabilityMeasure ReverseHistory} {μ ν : ProbabilityMeasure ReverseHistory}
    (p : LocalReverseWindows F P s f) (q : LocalReverseWindows F Q s f)
    (u : Tendsto P atTop (𝓝 μ)) (v : Tendsto Q atTop (𝓝 ν)) :
    ReverseCuts ((μ : Measure ReverseHistory).map reverseRows)
      ((ν : Measure ReverseHistory).map reverseRows) γ (fun m => reverseRowAccept m (Iic hi) f) := by
  intro ε ep
  obtain ⟨J,D,jp,dp,lim⟩ := local_reverse_good F ep
  refine ⟨J,D,jp,dp,fun n => ?_⟩
  let m := n+1
  let G := localGoodPaths (reverseClock s m) hi J D f
  have mg : MeasurableSet G := localGoodPaths_meas ..
  have bound {L : ℕ → ProbabilityMeasure ReverseHistory} {ρ : ProbabilityMeasure ReverseHistory}
      (obs : LocalReverseWindows F L s f) (weak : Tendsto L atTop (𝓝 ρ)) :
      ((ρ : Measure ReverseHistory).map reverseRows).real
        (suffixAt m ⁻¹' (reverseSum ⁻¹' G)ᶜ) ≤ ε :=
    (congrArg ENNReal.toReal ((reverse_suffix_push (obs.small weak) m).measure_preimage
      mg.compl.nullMeasurableSet)).trans_le (lim obs weak m hi)
  refine ⟨m,Nat.le_succ n,reverseSum ⁻¹' G,reverseSum_measurable mg,bound p u,bound q v,⟨{
    a := exp (reverseClock s m)
    b := exp hi
    pos := exp_pos _
    wide := reverseClock_wide le (Nat.succ_pos n)
    law := std.law (Nat.succ_pos n)
    read := id
    push := MeasurePreserving.id _
    wall := f
    cont := cf
    nonneg := ?_
    tail := fun y => ⇑(reverseSum y)
    good := ?_
    H := univ
    meas := MeasurableSet.univ
    full := ae_of_all _ (fun _ => mem_univ _)
    section_iff := ?_
  }⟩⟩
  · simp only [log_exp]
    exact fun t ht => fp t ht.2
  · simp only [log_exp]
    exact fun _ h => h
  · intro w _ y _
    simp only [reverseRowAccept,reverseSection,mem_ofPred_eq,mem_Iic,log_exp]
    rfl

theorem unique_local_history_limits {F : FBM.{0} (1/2)}
    {γ : ∀ m, Measure (ReverseHead m)} [∀ m, IsProbabilityMeasure (γ m)]
    {s hi : ℝ} {f : ℝ → ℝ} (std : StandardReversePrefix γ s hi) (le : s ≤ hi)
    (cf : Continuous f) (fp : ∀ t ∈ Iic hi, 0 ≤ f t)
    {P Q : ℕ → ProbabilityMeasure ReverseHistory} {μ ν : ProbabilityMeasure ReverseHistory}
    (p : LocalReverseWindows F P s f) (q : LocalReverseWindows F Q s f)
    (u : Tendsto P atTop (𝓝 μ)) (v : Tendsto Q atTop (𝓝 ν))
    (i : ReverseInvariant μ γ hi f) (j : ReverseInvariant ν γ hi f) :
    μ = ν := by
  have sm := p.small u
  have sn := q.small v
  let M := (μ : Measure ReverseHistory).map reverseRows
  let N := (ν : Measure ReverseHistory).map reverseRows
  let : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff reverseRows_continuous.measurable.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure N :=
    (Measure.isProbabilityMeasure_map_iff reverseRows_continuous.measurable.aemeasurable).mpr inferInstance
  have eq : M = N := by
    exact unique_from_reverse_cuts F M N γ
      (fun m => reverseRowAccept m (Iic hi) f)
      (fun m => reverseRowAccept_meas m (Iic hi) f)
      (fun m => reverse_split_to_row sm (γ m) (Iic hi) f (i m))
      (fun m => reverse_split_to_row sn (γ m) (Iic hi) f (j m)) (reverse_local_cuts std le cf fp p q u v)
  apply Subtype.ext
  exact (reverse_restore_eq sm).symm.trans
    ((congrArg (Measure.map reverseRestore) eq).trans (reverse_restore_eq sn))

theorem reverse_local_tendsto {F : FBM.{0} (1/2)}
    {γ : ∀ m, Measure (ReverseHead m)} [∀ m, IsProbabilityMeasure (γ m)]
    {s hi : ℝ} {f : ℝ → ℝ} (std : StandardReversePrefix γ s hi) (le : s ≤ hi)
    (cf : Continuous f) (fp : ∀ t ∈ Iic hi, 0 ≤ f t)
    {P Q : ℕ → ProbabilityMeasure ReverseHistory} {μ : ProbabilityMeasure ReverseHistory}
    (p : LocalReverseWindows F P s f) (q : LocalReverseWindows F Q s f)
    (u : Tendsto P atTop (𝓝 μ)) (i : ReverseInvariant μ γ hi f)
    (inv : ReverseLimitInvariant Q γ hi f) : Tendsto Q atTop (𝓝 μ) := by
  by_contra fail
  obtain ⟨S,hs,miss⟩ := not_tendsto_iff_exists_frequently_notMem.mp fail
  obtain ⟨k,mono,hk⟩ := extraction_of_frequently_atTop miss
  obtain ⟨ν,l,inc,v⟩ := (q.comp mono).cluster
  have ij := inv (k ∘ l) (mono.comp inc) ν v
  have eq := unique_local_history_limits std le cf fp p ((q.comp mono).comp inc) u v i ij
  subst ν
  obtain ⟨n,hn⟩ := (v.eventually_mem hs).exists
  exact hk (l n) hn

theorem reverse_local_convergence {F : FBM.{0} (1/2)}
    {γ : ∀ m, Measure (ReverseHead m)} [∀ m, IsProbabilityMeasure (γ m)]
    {s hi : ℝ} {f : ℝ → ℝ} (std : StandardReversePrefix γ s hi) (le : s ≤ hi)
    (cf : Continuous f) (fp : ∀ t ∈ Iic hi, 0 ≤ f t)
    {P : ℕ → ProbabilityMeasure ReverseHistory}
    (obs : LocalReverseWindows F P s f) (inv : ReverseLimitInvariant P γ hi f) :
    ∃ μ, Tendsto P atTop (𝓝 μ) ∧ ReverseInvariant μ γ hi f ∧
      (∀ᵐ z ∂(μ : Measure ReverseHistory), Tendsto z atTop (𝓝 0)) ∧
      Tendsto (fun n => (P n).map reverseRows) atTop (𝓝 (μ.map reverseRows)) := by
  obtain ⟨μ,k,mono,u⟩ := obs.cluster
  have i := inv k mono μ u
  have lim := reverse_local_tendsto std le cf fp (obs.comp mono) obs u i inv
  exact ⟨μ,lim,i,obs.small lim,
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ lim reverseRows_continuous⟩

#print axioms reverse_local_tendsto
#print axioms reverse_local_convergence
end KiwiLean.R033
