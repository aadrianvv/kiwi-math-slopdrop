import KiwiLean.R404.MixRates

/-! # Critical four-arm conditional laws on cylinders -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal GPSMarks Real
variable {s r b t n m : ℕ} {S : Set Site} {E F : Set Config} {ε : ℝ}

/-- A test with finite support strictly outside the square of radius r. -/
def Remote (r : ℕ) (E : Set Config) :=
  ∃ S : Set Site, S.Finite ∧ ReadsColors S E ∧ ∀ x ∈ S, r < latticeDist 0 x

theorem Remote.mono (h : Remote r E) (sr : s ≤ r) : Remote s E := by
  obtain ⟨U,fin,read,out⟩ := h
  exact ⟨U,fin,read,fun x hx => sr.trans_lt (out x hx)⟩

theorem Remote.compl (h : Remote r E) : Remote r Eᶜ := by
  obtain ⟨U,fin,read,out⟩ := h
  exact ⟨U,fin,fun {_ _} he => not_congr (read he),out⟩

theorem Remote.meas (h : Remote r E) : MeasurableSet E := by
  obtain ⟨U,fin,read,_⟩ := h
  exact read.measurableSet fin

theorem Remote.inter (e : Remote r E) (f : Remote r F) : Remote r (E ∩ F) := by
  obtain ⟨U,fin,read,out⟩ := e
  obtain ⟨V,fin',read',out'⟩ := f
  exact ⟨U ∪ V,fin.union fin',fun {_ _} he =>
    and_congr (read (he.mono subset_union_left)) (read' (he.mono subset_union_right)),
    fun x hx => hx.elim (out x) (out' x)⟩

def law (s t : ℕ) (E : Set Config) := joint s t E / charge s t

theorem law_nn (s t : ℕ) (E : Set Config) : 0 ≤ law s t E := div_nonneg (j_nn ..) (ch_nn ..)

theorem law_le (s t : ℕ) (E : Set Config) : law s t E ≤ 1 :=
  div_le_one_of_le₀ (j_le ..) (ch_nn ..)

theorem law_compl (E : Set Config) (meas : MeasurableSet E) (pos : 0 < charge s t) :
    law s t Eᶜ = 1 - law s t E := by
  have split : joint s t E + joint s t Eᶜ = charge s t := by
    exact measureReal_inter_add_sdiff meas
  unfold law
  have eq : joint s t Eᶜ = charge s t - joint s t E := eq_sub_iff_add_eq.mpr ((add_comm ..).trans split)
  rw [eq,sub_div,div_self pos.ne']

theorem law_mono (s t : ℕ) (e : E ⊆ F) : law s t E ≤ law s t F :=
  div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter Subset.rfl e)) (ch_nn ..)

theorem charge_mono (tp : 1 ≤ t) (rt : r ≤ s) :
    charge r t ≤ charge s t := measureReal_mono (crop rt tp le_rfl)

#print axioms law_compl
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
