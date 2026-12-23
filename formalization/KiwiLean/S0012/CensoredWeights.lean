import KiwiLean.S0012.CutoffSearch
import KiwiLean.S0012.BranchingPair
import KiwiLean.S0012.ShortestRoute
import KiwiLean.S0012.PositiveSplit

/-! The exact annealed distribution of the terminal vertex of the censored
uniform-shortest route. Observations in other cones are allowed; strict
descendants of the selected terminal never enter its selection weight. -/
namespace KiwiLean.S0012.Schedule
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
noncomputable section

variable (s : Schedule)

def shortSet (n : ℕ) (T : Tree) : Finset ℕ :=
  (Finset.range (T [])).filter fun i => s.shortPlan (fun U => s.CensoredOK U n) n T i

theorem mem_shortSet (n : ℕ) (T : Tree) (i : ℕ) :
    i∈s.shortSet n T ↔ i<T [] ∧ s.shortPlan (fun U=>s.CensoredOK U n) n T i := by simp [shortSet]

private theorem fixedCensoredTest (P : Prop) : MeasurableSet {_T : Tree | P} := by
  by_cases h : P <;> simp [h]

theorem measurableSet_censoredShort (n i : ℕ) : MeasurableSet {T : Tree | s.shortPlan (fun U=>s.CensoredOK U n) n T i} := by
  simp only [shortPlan,ofPred_exists]
  apply MeasurableSet.iUnion; intro w
  change MeasurableSet ({_T : Tree | (i::w).length ≤ s.depth n} ∩
    ({T : Tree | s.route (fun Y => s.CensoredOK Y n) n T (i::w)} ∩
    {T : Tree | ∀ z : Address, s.route (fun Y => s.CensoredOK Y n) n T z → (i::w).length ≤ z.length}))
  refine (fixedCensoredTest _).inter ((s.measurableSet_route (s.measurableSet_censoredOK n) n (i::w)).inter ?_)
  simp only [ofPred_forall]; apply MeasurableSet.iInter; intro z
  let R := {T : Tree | s.route (fun Y => s.CensoredOK Y n) n T z}
  change MeasurableSet {T : Tree | T∈R → (i::w).length ≤ z.length}
  by_cases hz : (i::w).length ≤ z.length
  · have he : {T : Tree | T∈R → (i::w).length ≤ z.length}=Set.univ := Set.eq_univ_of_forall (fun _ _=>hz)
    rw [he]; exact MeasurableSet.univ
  · have he : {T : Tree | T∈R → (i::w).length ≤ z.length}=Rᶜ := by
      ext T; exact ⟨fun h hr=>hz (h hr),fun h hr=>(h hr).elim⟩
    rw [he]; exact (s.measurableSet_route (s.measurableSet_censoredOK n) n z).compl

theorem measurable_shortSet (n : ℕ) : Measurable (s.shortSet n) := by
  apply measurable_finset_iff.mpr;intro i
  apply measurableSet_setOfPred.mp
  simp only [s.mem_shortSet,Set.ofPred_and]
  exact (measurableSet_lt measurable_const (measurable_pi_apply [])).inter (s.measurableSet_censoredShort n i)

theorem shortSet_states {n : ℕ} (hD : s.cap n < s.marker n)
    (hc : ∀ j,n<j→j<s.far n→s.cap j<s.marker n) {T U : Tree} (h : sameStopped (s.marker n) T U) :
    s.shortSet n T=s.shortSet n U := by
  ext i
  simp only [s.mem_shortSet,shortPlan,s.censoredRoute_states hD hc h,sameStopped_root h]

def terminalWeight (n : ℕ) : Address → Tree → ℝ≥0∞
  | [],T => if T []=s.marker n then 1 else 0
  | i::w,T => if T []=s.marker n then 0 else ENNReal.ofReal (unifSplit (s.shortSet n T) i)*terminalWeight n w (below T [i])

theorem measurable_terminalWeight (n : ℕ) (w : Address) : Measurable (s.terminalWeight n w) := by
  induction w with
  | nil => exact measurable_const.ite (measurableSet_eq_fun (measurable_pi_apply []) measurable_const) measurable_const
  | cons i w ih =>
    exact measurable_const.ite (measurableSet_eq_fun (measurable_pi_apply []) measurable_const)
      (((measurable_of_countable (fun A : Finset ℕ=>ENNReal.ofReal (unifSplit A i))).comp (s.measurable_shortSet n)).mul (ih.comp (measurable_below [i])))

theorem terminalWeight_off_marker (n : ℕ) (w : Address) (T : Tree) (h : T w≠s.marker n) :
    s.terminalWeight n w T=0 := by
  induction w generalizing T with
  | nil => simp [terminalWeight,h]
  | cons i w ih =>
    have hh : below T [i] w≠s.marker n := h
    simp [terminalWeight,ih _ hh]

theorem terminalWeight_states {n : ℕ} (hD : s.cap n < s.marker n)
    (hc : ∀ j,n<j→j<s.far n→s.cap j<s.marker n) (w : Address) {T U : Tree}
    (h : sameStopped (s.marker n) T U) : s.terminalWeight n w T=s.terminalWeight n w U := by
  induction w generalizing T U with
  | nil => simp only [terminalWeight,sameStopped_root h]
  | cons i w ih =>
    by_cases hd : T []=s.marker n
    · simp [terminalWeight,hd,←sameStopped_root h]
    · have hU : U []≠s.marker n := (sameStopped_root h) ▸ hd
      simp only [terminalWeight,hd,hU,ite_false,s.shortSet_states hD hc h,ih (sameStopped_child h hd i)]

theorem terminalWeight_reads_only (n : ℕ) (v : Address) (hD : s.cap n < s.marker n)
    (hc : ∀ j,n<j→j<s.far n→s.cap j<s.marker n) : Measurable[coords (strictDesc v)ᶜ] (s.terminalWeight n v) := by
  apply measurable_of_reads_only (s.measurable_terminalWeight n v)
  intro T U h
  have he := h (root_not_strictDesc v)
  by_cases hd : T v=s.marker n
  · exact s.terminalWeight_states hD hc v (terminal_changes_invisible _ v T U h hd)
  · rw [s.terminalWeight_off_marker n v T hd,s.terminalWeight_off_marker n v U (he ▸ hd)]

theorem selected_terminal_fresh (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) (hD : s.cap n < s.marker n)
    (hc : ∀ j,n<j→j<s.far n→s.cap j<s.marker n) {f : (ℕ→Tree)→ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ T,∑' v,s.terminalWeight n v T*f (forest v T) ∂gw ν=
      (∫⁻ T,∑' v,s.terminalWeight n v T ∂gw ν)*∫⁻ X,f X ∂Measure.infinitePi (fun _ : ℕ=>gw ν) :=
  weighted_stopping_forest ν (fun v => s.terminalWeight_reads_only n v hD hc) hf

#print axioms terminalWeight_reads_only
#print axioms selected_terminal_fresh
end
end KiwiLean.S0012.Schedule
