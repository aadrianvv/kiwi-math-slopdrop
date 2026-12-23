import KiwiLean.S0012.Generation
import KiwiLean.S0012.FreshSelection
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! Before exposing the reproduction of generation n its finite address set
is known. The conditional expectation below uses only disjoint coordinate
sigma-fields on the original Ulam product, without a conditional-law axiom. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
noncomputable section

abbrev beforeLevel (n : ℕ) : Set Address := {w | w.length < n}
abbrev exactLevel (n : ℕ) : Set Address := {w | w.length = n}

theorem level_eq_of_agree {n : ℕ} {T U : Tree} (h : EqOn T U (beforeLevel n)) :
    level T n = level U n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (fun v hv => h (show v ∈ beforeLevel (n+1) from Nat.lt.step hv))
    simp only [level,he]
    apply Finset.biUnion_congr rfl
    intro v hv
    have hl := ((mem_level U n v).mp hv).1
    rw [h (show v∈beforeLevel (n+1) from hl ▸ Nat.lt_succ_self _)]

theorem measurable_level (n : ℕ) : Measurable (fun T => level T n) :=
  measurable_to_countable' (fun s => measurableSet_level_eq n s)

theorem measurable_level_past (n : ℕ) : Measurable[coords (beforeLevel n)] (fun T => level T n) :=
  measurable_of_reads_only (measurable_level n) (fun _ _ h => level_eq_of_agree h)

theorem generation_children (T : Tree) (n : ℕ) :
    generation T (n+1) = ∑ v ∈ level T n, T v := by
  change ((level T n).biUnion fun v => (Finset.range (T v)).image fun i => v++[i]).card = _
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl; intro v _
    rw [Finset.card_image_of_injective _ (fun i j h => by simpa using List.append_cancel_left h),Finset.card_range]
  · intro v _ w _ hne
    refine Finset.disjoint_left.mpr ?_
    rintro u hu hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hw
    exact hne (by simpa using (congrArg List.dropLast he).symm)

/-- Disintegration at the actual random generation, including arbitrary
nonnegative tests of its newly exposed offspring vector. -/
theorem generation_fresh (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ)
    (F : Finset Address → Tree → ℝ≥0∞)
    (hF : ∀ A, Measurable[coords (exactLevel n)] (F A)) :
    ∫⁻ T, F (level T n) T ∂gw ν =
      ∑' A : Finset Address, gw ν {T | level T n=A} * ∫⁻ T, F A T ∂gw ν := by
  let a := fun (A : Finset Address) => {T : Tree | level T n=A}.indicator (fun _ : Tree => (1:ℝ≥0∞))
  have hs A : MeasurableSet[coords (beforeLevel n)] {T : Tree | level T n=A} :=
    (measurable_level_past n) (measurableSet_singleton A)
  have ha A : Measurable[coords (beforeLevel n)] (a A) := measurable_const.indicator (hs A)
  have hm A : Measurable (a A) := (ha A).mono (coords_le _) le_rfl
  have hD : Disjoint (beforeLevel n) (exactLevel n) := Set.disjoint_left.mpr fun w h h' => (Nat.ne_of_lt h) h'
  have hd := coords_independent ν hD
  have hsum (T : Tree) : F (level T n) T = ∑' A : Finset Address, a A T * F A T := by
    rw [tsum_eq_single (level T n)]; simp [a]
    intro A hn
    rw [show a A T=0 from Set.indicator_of_notMem (Ne.symm hn) _,zero_mul]
  calc
    _ = ∫⁻ T, ∑' A : Finset Address, a A T * F A T ∂gw ν := lintegral_congr hsum
    _ = ∑' A : Finset Address, ∫⁻ T, a A T * F A T ∂gw ν :=
      lintegral_tsum (fun A => ((hm A).mul ((hF A).mono (coords_le _) le_rfl)).aemeasurable)
    _ = _ := by
      apply tsum_congr; intro A
      rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (coords_le _) (coords_le _) hd (ha A) (hF A)]
      unfold a
      rw [lintegral_indicator (measurableSet_level_eq n A),lintegral_const, Measure.restrict_apply_univ,one_mul]

#print axioms generation_fresh
#print axioms generation_children
end
end KiwiLean.S0012
