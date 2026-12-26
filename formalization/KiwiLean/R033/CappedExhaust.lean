import KiwiLean.R033.DoubleShell

/-! On every fixed time interval the capped tests increase to the full joined test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem capped_exhaust (F : FBM.{0} (1/2)) (G : PathLaw stationary) (l : ℝ) (K : ℕ) :
    Tendsto (fun n : ℕ => cappedMass F G l K n) atTop
      (𝓝 ((doubleMeasure F G K).real (doublePass F G l K))) := by
  let W := doubleMeasure F G K
  let A := doublePass F G l K
  let B := fun n : ℕ => A ∩ doubleCap F G l K (joinWidth n)
  have mono : Monotone B := by
    intro n m h z hz
    have le (t : ℝ) : exteriorCap (joinWidth n) t ≤ exteriorCap (joinWidth m) t := by
      unfold exteriorCap joinWidth
      gcongr
    exact ⟨hz.1,⟨fun t ht => (hz.2.1.1 t ht).trans (le t),
      fun t ht => (hz.2.1.2 t ht).trans (le t)⟩,hz.2.2⟩
  have full : (⋃ n, B n) = A := by
    refine Set.Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro z hz
    have bound (g : C(ℝ,ℝ)) : ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
        ∀ t ∈ Icc l 0, g t ≤ exteriorCap (joinWidth m) t := by
      obtain ⟨b,hb⟩ := isCompact_Icc.bddAbove_image (K:=Icc l 0)
        (show Continuous (fun t => g t / exp (t/2)) by fun_prop (disch := intros; positivity)).continuousOn
      obtain ⟨n,hn⟩ := exists_nat_ge (b / (2 * exp 1))
      refine ⟨n,fun m hm t ht => (div_le_iff₀ (exp_pos _)).mp ?_⟩
      exact (show g t / exp (t/2) ≤ b from hb ⟨t,ht,rfl⟩).trans
        ((div_le_iff₀' (by positivity : 0 < 2 * exp 1)).mp (hn.trans (Nat.cast_le.mpr hm)))
    obtain ⟨n,hn⟩ := bound (reverseWindowHistory F l 0 K z.1.1 0)
    obtain ⟨m,hm⟩ := bound (reverseWindowHistory F l 0 K z.1.2 0)
    exact mem_iUnion.mpr ⟨max n m,hz,⟨hn _ (le_max_left ..),hm _ (le_max_right ..)⟩,mem_univ _⟩
  have lim := (ENNReal.tendsto_toReal (measure_ne_top W _)).comp
    (tendsto_measure_iUnion_atTop (μ:=W) mono)
  rw [full] at lim
  exact lim

#print axioms capped_exhaust
end KiwiLean.R033
