import KiwiLean.R033.ReverseHistoryConvergence

/-! A moving wall may vary at the remote end. It suffices to dominate
it by a fixed wall agreeing with the limiting wall on each prescribed
right half-line. The cutoff can depend on that half-line. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def LocalReverseWindows (F : FBM.{0} (1/2)) (P : ℕ → ProbabilityMeasure ReverseHistory)
    (s : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, ∃ g, EqOn g f (Ici r) ∧ ExpandingReverseWindows F P s g

variable {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s : ℝ} {f : ℝ → ℝ} {μ : ProbabilityMeasure ReverseHistory}

theorem LocalReverseWindows.comp (obs : LocalReverseWindows F P s f) {k : ℕ → ℕ}
    (mono : StrictMono k) : LocalReverseWindows F (P ∘ k) s f := by
  intro r
  obtain ⟨g,e,H⟩ := obs r
  exact ⟨g,e,H.comp mono⟩

theorem LocalReverseWindows.cluster (obs : LocalReverseWindows F P s f) :
    ∃ (μ : ProbabilityMeasure ReverseHistory) (k : ℕ → ℕ),
      StrictMono k ∧ Tendsto (P ∘ k) atTop (𝓝 μ) := by
  obtain ⟨_,_,p⟩ := obs 0
  exact reverse_history_cluster p

theorem LocalReverseWindows.small (obs : LocalReverseWindows F P s f)
    (weak : Tendsto P atTop (𝓝 μ)) :
    ∀ᵐ z ∂(μ : Measure ReverseHistory), Tendsto z atTop (𝓝 0) := by
  obtain ⟨_,_,p⟩ := obs 0
  exact reverse_history_small_ae p weak

def localGoodPaths (s hi J D : ℝ) (f : ℝ → ℝ) : Set C(ℝ,ℝ) :=
  {z | goodReverseSuffix s hi J D (1/2) f z}

theorem localGoodPaths_meas (s hi J D : ℝ) (f : ℝ → ℝ) :
    MeasurableSet (localGoodPaths s hi J D f) := by
  rw [localGoodPaths,← reverseTests_exhaust s hi J D f (fun y : C(ℝ,ℝ) => ⇑y)]
  exact MeasurableSet.iInter fun n =>
    (reverseTests_closed _ _ _ _ _ _ (fun _ => by fun_prop) n).measurableSet

theorem local_reverse_good (F : FBM.{0} (1/2)) {ε : ℝ} (ep : 0 < ε) :
    ∃ J D : ℝ, 0 ≤ J ∧ 0 ≤ D ∧
    ∀ {P : ℕ → ProbabilityMeasure ReverseHistory} {μ : ProbabilityMeasure ReverseHistory}
      {s : ℝ} {f : ℝ → ℝ}, LocalReverseWindows F P s f → Tendsto P atTop (𝓝 μ) →
    ∀ (m : ℕ) (hi : ℝ), (μ.map (reverseAt m) : Measure C(ℝ,ℝ)).real
      (localGoodPaths (reverseClock s m) hi J D f)ᶜ ≤ ε := by
  obtain ⟨J,D,jp,dp,lim⟩ := signed_reverse_limit F ep
  refine ⟨J,D,jp,dp,?_⟩
  intro P μ s f obs weak m hi
  let U := μ.map (reverseAt m)
  let a := reverseClock s m
  let y := fun z : C(ℝ,ℝ) => ⇑z
  have cy (t : ℝ) : Continuous (fun z => y z t) := by unfold y; fun_prop
  have weak' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ weak
    (reverseAt_continuous m)
  have mass (n : ℕ) : ENNReal.ofReal (1-ε) ≤
      (U : Measure C(ℝ,ℝ)) (reverseTests a hi J D f y n) := by
    obtain ⟨g,e,o⟩ := obs (a-J-n)
    obtain ⟨me,bd⟩ := lim weak' a hi g y cy (o m)
    rw [measureReal_compl me,probReal_univ] at bd
    let B := localGoodPaths a hi J D g
    have sub : B ⊆ reverseTests a hi J D f y n := by
      intro z hz
      refine ⟨hz.1,?_,?_⟩
      · intro t ht
        rw [← e (show t ∈ Ici (a-J-n) from (sub_le_self _ (Nat.cast_nonneg n)).trans ht.1)]
        exact hz.2.1 t ht
      · intro t ht
        rw [← e (show t ∈ Ici (a-J-n) from ht.1)]
        exact hz.2.2 t ht.2
    exact le_trans ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (U : Measure C(ℝ,ℝ)) B)).mpr
      (sub_le_comm.mp bd)) (measure_mono sub)
  have cost := reverseTests_limit (P := fun _ => U) tendsto_const_nhds a hi J D f y cy _
    (fun n => Eventually.of_forall (fun _ => mass n))
  rw [measureReal_compl (localGoodPaths_meas ..),probReal_univ]
  exact sub_le_comm.mp ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp cost)

#print axioms local_reverse_good
end KiwiLean.R033
