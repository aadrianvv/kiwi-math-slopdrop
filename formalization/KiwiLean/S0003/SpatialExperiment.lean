import KiwiLean.S0003.SpatialMesh

/-! The survey experiment for a chosen spatial mesh. The law and
candidate intensities, their bounds and the representative events
are constructed directly from the raw vacancy data. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Spatial
open MeasureTheory Real Set Arrangement

variable {α Ω M : Type*} [LinearOrder α] [PseudoMetricSpace M] [MeasurableSpace Ω]
    {d : ℕ} (s retained : Finset α) (z : α → M) (r R : ℝ)

def degree : ℕ := max 1 (retained.sup fun i => (ball retained z R i).card)

lemma degree_bound (j : α) : (ball retained z R j).card ≤ degree retained z R := by
  by_cases hj : j ∈ retained
  · exact (Finset.le_sup (f := fun i => (ball retained z R i).card) hj).trans (le_max_right _ _)
  simp [ball,hj,degree]

lemma degree_le {k : ℕ} (hk : 1 ≤ k)
    (bound : ∀ i ∈ retained, (ball retained z R i).card ≤ k) :
    degree retained z R ≤ k :=
  max_le hk (Finset.sup_le bound)

variable (hd : 3 ≤ d) (P : Measure Ω) [IsProbabilityMeasure P]
    (A : α → Set Ω) (meas : ∀ j, MeasurableSet (A j))
    (D : α → Chart d) (a x ζ c : ℝ)

def experiment (hd : 3 ≤ d) (meas : ∀ j, MeasurableSet (A j)) : Experiment α Ω where
  grid := mesh retained z R
  law := P
  prob := inferInstance
  event := (mesh s z r).keep A
  meas := (mesh s z r).keep_meas meas
  weight i := exp (-corrected d a r x ζ) * representativeChance c (D i)
  nn i := mul_nonneg (exp_pos _).le (test_mem hd c ∅ (D i)).2.1
  degree := degree retained z R
  deg_nn := Nat.cast_nonneg _
  deg j := Nat.cast_le.mpr (degree_bound _ _ _ j)
  cap := exp (-corrected d a r x ζ)
  cap_nn := (exp_pos _).le
  bound i _ := mul_le_of_le_one_right (exp_pos _).le (test_mem hd c ∅ (D i)).2.2

theorem survey (sub : retained ⊆ s) :
    (experiment s retained z r R P A D a x ζ c hd meas).Survey (mesh s z r) A :=
  ⟨sub,fun _ _ => rfl⟩

end KiwiLean.S0003.Spatial
