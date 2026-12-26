import KiwiLean.R033.WindowHistoryTight

/-! The estimated cost of a failed finite test gives both a gap over
the receding tail and control of the limiting suffix, uniformly in the cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal MeasureTheory Topology

variable {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s C M : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}

theorem WindowTilt.good {ε : ℝ} (mp : 0 < M) (cn : 0 ≤ C) (bound : WindowHeightBound F C)
    (ep : 0 < ε) :
    ∃ J D : ℝ, 0 ≤ J ∧ 0 ≤ D ∧
    ∀ {P : ℕ → ProbabilityMeasure ReverseHistory} {μ : ProbabilityMeasure ReverseHistory}
      {s : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ},
      WindowTilt F P s l K g M → (∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r)) →
      Tendsto P atTop (𝓝 μ) → ∀ m : ℕ, (μ.map (reverseAt m) : Measure C(ℝ,ℝ)).real
      (localGoodPaths (reverseClock s m) s J D f)ᶜ ≤ ε := by
  obtain ⟨J,D,jp,dp,lim⟩ := WindowTilt.test_prices mp cn bound ep
  refine ⟨J,D,jp,dp.le,?_⟩
  intro P μ s l K g f p agree weak m
  let a := reverseClock s m
  let y := fun z : C(ℝ,ℝ) => ⇑z
  have cy (t : ℝ) : Continuous (fun z => y z t) := by unfold y; fun_prop
  have weak' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ weak
    (reverseAt_continuous m)
  rw [measureReal_compl (localGoodPaths_meas ..),probReal_univ]
  apply sub_le_comm.mp
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  apply reverseTests_limit weak' a s J D f y cy
  intro n
  filter_upwards [p.grow.eventually_le_atBot (a-J-n), agree (a-J-n)] with i hi e
  have bd := lim p i m J n le_rfl hi
  rw [measureReal_compl (reverseTests_closed _ _ _ _ _ y cy n).measurableSet,probReal_univ] at bd
  refine le_trans ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
    (sub_le_comm.mp bd)) (measure_mono ?_)
  intro z hz
  refine ⟨hz.1,?_,?_⟩
  · intro t ht
    rw [← e (show t ∈ Ici (a-J-n) from (sub_le_self _ (Nat.cast_nonneg n)).trans ht.1)]
    exact hz.2.1 t ht
  · intro t ht
    rw [← e (show t ∈ Ici (a-J-n) from ht.1)]
    exact hz.2.2 t ht

theorem WindowTilt.gap {ε : ℝ} (mp : 0 < M) (cn : 0 ≤ C) (bound : WindowHeightBound F C)
    (ep : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {P : ℕ → ProbabilityMeasure ReverseHistory}
      {s : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}, WindowTilt F P s l K g M →
      ∀ i m, R ≤ reverseClock s m-l i →
      ((P i).map (reverseAt m) : Measure C(ℝ,ℝ)).real
        {y | ∀ t ∈ Icc (l i) (reverseClock s m-R),
          y t ≤ g i t - exp ((t-reverseClock s m)/2)}ᶜ ≤ ε := by
  obtain ⟨j,D,jp,_,lim⟩ := WindowTilt.test_prices mp cn bound ep
  refine ⟨j+1,by positivity,?_⟩
  intro P s l K g p i m wide
  let w := reverseClock s m-l i
  let n := ⌊w-j⌋₊
  let J := w-n
  have jl : j ≤ J := by unfold J n; linarith [Nat.floor_le (show 0 ≤ w-j by unfold w; linarith)]
  have ju : J ≤ j+1 := by unfold J n; linarith [Nat.lt_floor_add_one (w-j)]
  have eq : reverseClock s m-J-n = l i := by unfold J w; ring
  apply le_trans _ (lim p i m J n jl eq.ge)
  apply measureReal_mono (compl_subset_compl.mpr ?_)
  intro z hz t ht
  exact hz.2.2 t ⟨eq.trans_le ht.1,by linarith only [ht.2,ju]⟩

#print axioms WindowTilt.good
#print axioms WindowTilt.gap
end KiwiLean.R033
