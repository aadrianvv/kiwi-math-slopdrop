import KiwiLean.S0012.MarkerCount
import KiwiLean.S0012.Visibility
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The random number of uncensored terminal markers is a sum over a
fixed finite set of possible stems, before random routing occurs. This
identifies the sum of all fixed-stem error budgets with the *actual*
capped branching first moment. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
noncomputable section

def capWords (B : ℕ) : ℕ→Finset Address
  | 0 => {[]}
  | n+1 => (Finset.range B).biUnion fun i => (capWords B n).image (List.cons i)

theorem mem_capWords_length {B n : ℕ} {w : Address} (h : w∈capWords B n) : w.length=n := by
  induction n generalizing w with
  | zero =>
    have he : w=[] := by simpa [capWords] using h
    simp [he]
  | succ n ih =>
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    simp [ih hu]

theorem way_mem_capWords {B D : ℕ} {T : Tree} {w : Address} (h : way B D T w) : w∈capWords B w.length := by
  induction w generalizing T with
  | nil => simp [capWords]
  | cons i w ih =>
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_range.mpr (h.1.trans_le h.2.1),Finset.mem_image.mpr ⟨w,ih h.2.2,rfl⟩⟩

theorem sum_capWords_succ {A : Type*} [AddCommMonoid A] (B n : ℕ) (f : Address→A) :
    ∑ w∈capWords B (n+1),f w=∑ i∈Finset.range B,∑ w∈capWords B n,f (i::w) := by
  rw [capWords,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl;intro i _
    exact Finset.sum_image (fun _ _ _ _ he => (List.cons.inj he).2)
  · intro i _ j _ hne; apply Finset.disjoint_left.mpr
    intro w hi hj
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hi
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hj
    exact hne (List.cons.inj (hu.trans hv.symm)).1

theorem cappedCount_word_sum (B D n : ℕ) (T : Tree) :
    cappedCount B D n T=∑ w∈capWords B n,if way B D T w then 1 else 0 := by
  induction n generalizing T with
  | zero =>
    simp only [cappedCount,capWords,Finset.sum_singleton,way]
    by_cases h : T []=D <;> simp [h]
  | succ n ih =>
    rw [sum_capWords_succ,cappedCount]
    by_cases h : T []≤B
    · simp only [h,ite_true]
      calc
        _ = ∑ i∈Finset.range (T []), ∑ w∈capWords B n,if way B D (below T [i]) w then 1 else 0 := by
          apply Finset.sum_congr rfl; intro i _; simpa only [forest,List.nil_append] using ih (below T [i])
        _ = ∑ i∈Finset.range B,if i<T [] then ∑ w∈capWords B n,if way B D (below T [i]) w then 1 else 0 else 0 := by
          rw [←Finset.sum_filter]
          congr 1; ext i; simp only [Finset.mem_filter,Finset.mem_range]
          exact ⟨fun hi => ⟨hi.trans_le h,hi⟩,fun hh=>hh.2⟩
        _ = _ := by
          apply Finset.sum_congr rfl; intro i _
          by_cases hi : i<T [] <;> simp [way,hi,h]
    · simp [way,h]

theorem sum_way_probability (ν : Measure ℕ) [IsProbabilityMeasure ν] (B D n : ℕ) :
    ∑ w∈capWords B n,gw ν {T : Tree | way B D T w} = cappedMean ν B ^ n * ν {D} := by
  have he (T : Tree) : (cappedCount B D n T:ℝ≥0∞) =
      ∑ w∈capWords B n,{U : Tree | way B D U w}.indicator (fun _ => (1:ℝ≥0∞)) T := by
    rw [cappedCount_word_sum,Nat.cast_sum]
    apply Finset.sum_congr rfl; intro w _
    by_cases h : way B D T w <;> simp [h]
  have h := cappedCount_mean ν B D n
  simp_rw [he] at h
  rw [lintegral_finsetSum (f:=fun w=>{U : Tree | way B D U w}.indicator (fun _ => (1:ℝ≥0∞))) _
    (fun w _=>measurable_const.indicator (measurableSet_way B D w))] at h
  simpa only [lintegral_indicator (measurableSet_way _ _ _),lintegral_const, Measure.restrict_apply_univ,one_mul] using h

#print axioms sum_way_probability
end
end KiwiLean.S0012
