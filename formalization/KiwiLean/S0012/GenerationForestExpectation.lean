import KiwiLean.S0012.LevelForestFresh
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Any uniform bound on the iid forest of a fixed generation transfers
to its actual random address set. All conditioning is on Ulam coordinates
strictly before the generation, not on the descendant test. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem generation_forest_expected_bound (n : ℕ) (F : (A : Finset Address)→(A→Tree)→ℝ≥0∞)
    (hF : ∀ A,Measurable (F A)) (C : ℝ≥0∞)
    (hBound : ∀ A : Finset Address, (∀ v∈A,v.length=n) →
      ∫⁻ X,F A X ∂Measure.infinitePi (fun _ : A=>gw ν) ≤ C) :
    ∫⁻ T, F (level T n) (levelForest (level T n) T) ∂gw ν ≤ C := by
  let E (A : Finset Address) : Set Tree := {T|level T n=A}
  let H (A : Finset Address) (T : Tree) := (E A).indicator (fun _=>1) T*F A (levelForest A T)
  have he (A : Finset Address) : MeasurableSet (E A) := measurableSet_level_eq n A
  have hH (A : Finset Address) : Measurable (H A) :=
    (measurable_const.indicator (he A)).mul ((hF A).comp (measurable_levelForest A))
  have eq (T : Tree) : F (level T n) (levelForest (level T n) T)=∑' A : Finset Address,H A T := by
    rw [tsum_eq_single (level T n)]
    · simp [H,E]
    · intro A hne; simp [H,E,Ne.symm hne]
  simp_rw [eq]
  rw [lintegral_tsum fun A=>(hH A).aemeasurable]
  have hOne : ∑' A : Finset Address,gw ν (E A)=1 := by
    have Hunion : (⋃ A : Finset Address,E A)=Set.univ := by
      ext T; exact ⟨fun _=>trivial,fun _=>mem_iUnion.mpr ⟨level T n,rfl⟩⟩
    have hd : Pairwise (fun A B => Disjoint (E A) (E B)) := by
      intro A B hab
      apply Set.disjoint_left.mpr
      intro T ha hb
      exact hab (ha.symm.trans hb)
    rw [←measure_iUnion hd he,Hunion,measure_univ]
  calc
    _ ≤ ∑' A : Finset Address,gw ν (E A)*C := by
      apply ENNReal.tsum_le_tsum
      intro A
      by_cases hA : ∀ v∈A,v.length=n
      · exact (weighted_levelForest_fresh ν A n hA (hF A)).le.trans (by gcongr; exact hBound A hA)
      · have empty : E A=∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro T ht
          apply hA
          intro v hv
          exact ((mem_level T n v).mp (ht.symm ▸ hv)).1
        simp [H,empty]
    _ = _ := by rw [ENNReal.tsum_mul_right,hOne,one_mul]

#print axioms generation_forest_expected_bound
end
end KiwiLean.S0012
