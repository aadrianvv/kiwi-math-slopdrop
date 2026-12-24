import KiwiLean.S0012.PositiveSplit
import KiwiLean.S0012.Visibility
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! The intrinsic flow's true, noisy transition, including the default split
when no finite maximal visible marker or no candidate is present. -/
noncomputable section
open Set MeasureTheory
namespace KiwiLean.S0012.Schedule

variable (s : Schedule)

def Ranked (T : Tree) (n : ℕ) : Prop := s.Visible T n ∧ s.FullOK T n

theorem ranked_unique {T : Tree} {i j : ℕ} (hi : s.Ranked T i) (hj : s.Ranked T j) : i = j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact hi.2 j h hj.1
  · exact hj.2 i h hi.1

theorem measurableSet_ranked (n : ℕ) : MeasurableSet {T | s.Ranked T n} :=
  (s.measurableSet_visible n).inter (s.measurableSet_fullOK n)

def rankCode (T : Tree) : ℕ := by
  classical
  exact if h : ∃ n, s.Ranked T n then Nat.find h + 1 else 0

theorem rankCode_succ_iff (T : Tree) (n : ℕ) :
    s.rankCode T = n+1 ↔ s.Ranked T n := by
  classical
  unfold rankCode
  split
  next h =>
    simp only [Nat.add_right_cancel_iff]
    exact ⟨fun he => he ▸ Nat.find_spec h, fun hn => s.ranked_unique (Nat.find_spec h) hn⟩
  next h => simp [not_exists.mp h n]

theorem measurable_rankCode : Measurable s.rankCode := by
  classical
  apply measurable_to_countable'; intro n
  cases n with
  | zero =>
    have he : s.rankCode ⁻¹' ({0} : Set ℕ) = (⋃ n : ℕ, {T | s.Ranked T n})ᶜ := by
      ext T; by_cases h : ∃ n, s.Ranked T n <;> simp [rankCode,h]
      exact not_exists.mp h
    rw [he]; exact (MeasurableSet.iUnion s.measurableSet_ranked).compl
  | succ n =>
    have he : s.rankCode ⁻¹' ({n+1} : Set ℕ) = {T | s.Ranked T n} := by
      ext T; exact s.rankCode_succ_iff T n
    rw [he]; exact s.measurableSet_ranked n

def ShortChild (n : ℕ) (T : Tree) (i : ℕ) : Prop :=
  ∃ w : Address, (i::w).length ≤ s.depth n ∧
    s.route (fun Y => s.FullOK Y n) n T (i::w) ∧
    ∀ z : Address, s.route (fun Y => s.FullOK Y n) n T z → (i::w).length ≤ z.length

private theorem fixedTest (P : Prop) : MeasurableSet {_T : Tree | P} := by
  by_cases h : P <;> simp [h]

theorem measurableSet_shortChild (n i : ℕ) : MeasurableSet {T | s.ShortChild n T i} := by
  simp only [ShortChild,ofPred_exists]
  apply MeasurableSet.iUnion; intro w
  change MeasurableSet ({_T : Tree | (i::w).length ≤ s.depth n} ∩
    ({T : Tree | s.route (fun Y => s.FullOK Y n) n T (i::w)} ∩
    {T : Tree | ∀ z : Address, s.route (fun Y => s.FullOK Y n) n T z → (i::w).length ≤ z.length}))
  refine (fixedTest _).inter ((s.measurableSet_route (s.measurableSet_fullOK n) n (i::w)).inter ?_)
  simp only [ofPred_forall]; apply MeasurableSet.iInter; intro z
  let R := {T : Tree | s.route (fun Y => s.FullOK Y n) n T z}
  change MeasurableSet {T : Tree | T∈R → (i::w).length ≤ z.length}
  by_cases hz : (i::w).length ≤ z.length
  · have he : {T : Tree | T∈R → (i::w).length ≤ z.length}=Set.univ := Set.eq_univ_of_forall (fun _ _=>hz)
    rw [he]; exact MeasurableSet.univ
  · have he : {T : Tree | T∈R → (i::w).length ≤ z.length}=Rᶜ := by
      ext T; exact ⟨fun h hr=>hz (h hr),fun h hr=>(h hr).elim⟩
    rw [he]; exact (s.measurableSet_route (s.measurableSet_fullOK n) n z).compl

def ChildTest (n : ℕ) (T : Tree) (i : ℕ) : Prop :=
  if T [] = s.marker n then s.eligible (fun Y => s.FullOK Y (n+1)) (n+1) (below T [i])
  else s.ShortChild n T i

theorem measurableSet_childTest (n i : ℕ) : MeasurableSet {T | s.ChildTest n T i} := by
  classical
  have hm : MeasurableSet {T : Tree | T [] = s.marker n} :=
    measurableSet_eq_fun (measurable_pi_apply []) measurable_const
  have hb := measurable_below [i] (s.measurableSet_eligible (s.measurableSet_fullOK (n+1)) (n+1))
  have hr := s.measurableSet_shortChild n i
  have he : {T | s.ChildTest n T i} =
      ({T | T [] = s.marker n} ∩ {T | s.eligible (fun Y => s.FullOK Y (n+1)) (n+1) (below T [i])})
      ∪ ({T | T [] ≠ s.marker n} ∩ {T | s.ShortChild n T i}) := by
    ext T; by_cases h : T [] = s.marker n <;> simp [ChildTest,h]
  rw [he]; exact (hm.inter hb).union (hm.compl.inter hr)

def candidates (n : ℕ) (T : Tree) : Finset ℕ := by
  classical
  exact (Finset.range (T [])).filter (s.ChildTest n T)

theorem candidates_subset (n : ℕ) (T : Tree) : s.candidates n T ⊆ Finset.range (T []) :=
  by classical exact Finset.filter_subset _ _

def stage (n : ℕ) (T : Tree) := if T [] = s.marker n then n+1 else n

def splitAt (s : Schedule) (k : ℕ) (T : Tree) (i : ℕ) : ℝ :=
  match k with
  | 0 => unifSplit (Finset.range (T [])) i
  | n+1 => positiveSplit (s.stage n T) (Finset.range (T [])) (s.candidates n T) i

def transition (T : Tree) (i : ℕ) : ℝ := s.splitAt (s.rankCode T) T i

theorem transition_pos (T : Tree) {i : ℕ} (hi : i < T []) : 0 < s.transition T i := by
  unfold transition
  cases s.rankCode T with
  | zero => simpa [splitAt,unifSplit,hi] using (by exact_mod_cast (Nat.zero_le i).trans_lt hi : 0 < (T [] : ℝ))
  | succ n => exact positiveSplit_pos _ _ _ (Finset.mem_range.mpr hi)

theorem transition_sum (T : Tree) (hT : 0 < T []) :
    ∑ i ∈ Finset.range (T []), s.transition T i = 1 := by
  unfold transition
  have hC : (Finset.range (T [])).Nonempty := ⟨0, Finset.mem_range.mpr hT⟩
  cases s.rankCode T with
  | zero => exact sum_unifSplit _ _ (by rfl) hC
  | succ n => exact positiveSplit_sum _ _ _ (s.candidates_subset n T) hC

theorem transition_off (T : Tree) {i : ℕ} (hi : T [] ≤ i) : s.transition T i = 0 := by
  unfold transition
  cases s.rankCode T with
  | zero => simp [splitAt,unifSplit,Nat.not_lt.mpr hi]
  | succ n =>
    exact positiveSplit_off _ _ _ (s.candidates_subset n T) (by simpa using Nat.not_lt.mpr hi)

#print axioms KiwiLean.S0012.Schedule.transition_sum
#print axioms KiwiLean.S0012.Schedule.transition_pos
end KiwiLean.S0012.Schedule
