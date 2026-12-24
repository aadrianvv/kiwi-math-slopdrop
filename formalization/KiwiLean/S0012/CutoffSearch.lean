import KiwiLean.S0012.FreshSelection
import KiwiLean.S0012.Visibility

/-! Inspecting the censored search, even over all candidates, is safe at the
specified terminal: everything strictly below that marker stays independent. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory

namespace KiwiLean.S0012

theorem sameStopped_refl (D : ℕ) (T : Tree) : sameStopped D T T := by
  intro w
  induction w generalizing T with
  | nil => rfl
  | cons i w ih => exact ⟨rfl,fun _ => ih _⟩

private theorem eqOn_child (v : Address) (i : ℕ) {T U : Tree}
    (h : EqOn T U (strictDesc (i::v))ᶜ) : EqOn (below T [i]) (below U [i]) (strictDesc v)ᶜ := by
  intro w hw
  apply h
  intro he
  rcases he with ⟨j,u,hu⟩
  apply hw
  exact ⟨j,u,(List.cons.inj hu).2⟩

private theorem eqOn_other_child (v : Address) {i j : ℕ} (hij : i ≠ j) {T U : Tree}
    (h : EqOn T U (strictDesc (i::v))ᶜ) : below T [j] = below U [j] := by
  funext w
  apply h
  rintro ⟨a,u,hu⟩
  exact hij (List.cons.inj hu).1.symm

private theorem terminal_not_inside (v : Address) : v ∉ strictDesc v := by
  rintro ⟨i,w,he⟩
  have ha := congrArg List.length he
  simp at ha

theorem terminal_changes_invisible (D : ℕ) (v : Address) (T U : Tree)
    (h : EqOn T U (strictDesc v)ᶜ) (hD : T v = D) : sameStopped D T U := by
  induction v generalizing T U with
  | nil =>
    have hroot := h (terminal_not_inside [])
    intro w
    cases w with
    | nil => exact hroot
    | cons i w => exact ⟨hroot,fun hn => (hn hD).elim⟩
  | cons i v ih =>
    have hroot : T [] = U [] := by apply h; rintro ⟨j,u,hu⟩; simp at hu
    intro w
    cases w with
    | nil => exact hroot
    | cons j w =>
      refine ⟨hroot,fun _ => ?_⟩
      by_cases hj : i = j
      · subst j
        exact ih (below T [i]) (below U [i]) (eqOn_child v i h) hD w
      · rw [eqOn_other_child v hj h]; exact sameStopped_refl _ _ _

theorem marker_test_reads_only {D : ℕ} (v : Address) {P : Tree → Prop}
    (hP : MeasurableSet {T | P T})
    (hstop : ∀ T U, sameStopped D T U → (P T ↔ P U)) :
    MeasurableSet[coords (strictDesc v)ᶜ] {T | T v = D ∧ P T} := by
  let Q := fun T : Tree => T v = D ∧ P T
  have hm : Measurable Q := measurableSet_setOfPred.mp
    ((measurableSet_eq_fun (measurable_pi_apply v) measurable_const).inter hP)
  change MeasurableSet[coords (strictDesc v)ᶜ] {T | Q T}
  have hr : ∀ T U, EqOn T U (strictDesc v)ᶜ → Q T = Q U := by
    intro T U h
    have hroot := h (terminal_not_inside v)
    apply propext
    by_cases hx : T v = D
    · have hy : U v = D := hroot ▸ hx
      simpa [Q,hx,hy] using hstop T U (terminal_changes_invisible D v T U h hx)
    · have hy : U v ≠ D := hroot ▸ hx
      simp [Q,hx,hy]
  exact (@measurableSet_setOfPred Tree (coords (strictDesc v)ᶜ) Q).mpr (measurable_of_reads_only (S := (strictDesc v)ᶜ) (f := Q) hm hr)

/-- Concrete non-revelation for the event that at least one censored route
exists (not just one previously prescribed deterministic route). -/
theorem Schedule.censoredEligibility_reads_only (s : Schedule) (n : ℕ) (v : Address)
    (hD : s.cap n < s.marker n) (hc : ∀ j, n < j → j < s.far n → s.cap j < s.marker n) :
    MeasurableSet[coords (strictDesc v)ᶜ] {T |
      T v = s.marker n ∧ s.eligible (fun Y => s.CensoredOK Y n) n T} := by
  apply marker_test_reads_only v (s.measurableSet_eligible (s.measurableSet_censoredOK n) n)
  intro T U h
  simp only [Schedule.eligible, s.censoredRoute_states hD hc h]

theorem Schedule.censoredEligibility_fresh (s : Schedule) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (n : ℕ) (v : Address) (hD : s.cap n < s.marker n)
    (hc : ∀ j, n < j → j < s.far n → s.cap j < s.marker n)
    {B : Set (ℕ → Tree)} (hB : MeasurableSet B) :
    let A := {T : Tree | T v = s.marker n ∧ s.eligible (fun Y => s.CensoredOK Y n) n T}
    gw ν (A ∩ (forest v ⁻¹' B)) = gw ν A * Measure.infinitePi (fun _ : ℕ => gw ν) B :=
  fresh_forest ν v (s.censoredEligibility_reads_only n v hD hc) hB

#print axioms KiwiLean.S0012.Schedule.censoredEligibility_fresh
end KiwiLean.S0012
