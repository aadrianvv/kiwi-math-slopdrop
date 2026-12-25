import KiwiLean.R404.RingRoughSignalCountable

/-! The individual observations are measurable before selecting any
coupling. The two terminal sets and even the domain may be arbitrary
subsets of the countable lattice. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

theorem path_measurable {W : Config → Set Site} (meas : ∀ x, MeasurableSet {ω | x ∈ W ω})
    (P Q : Set Site) : MeasurableSet {ω | across (W ω) P Q} := by
  have eq : {ω | across (W ω) P Q} =
      ⋃ i : P × Q, {ω | Walk (W ω) i.1.val i.2.val} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨x,hx,y,hy,w⟩ => ⟨(⟨x,hx⟩,⟨y,hy⟩),w⟩,
      fun ⟨i,w⟩ => ⟨_,i.1.property,_,i.2.property,w⟩⟩
  rw [eq]
  exact MeasurableSet.iUnion fun _ => measurableSet_walk meas _ _

theorem portal_measurable (F : Finset Pixel) (a : ℝ) (C m : ℕ) (q : Rim.RoadIndex (C*m))
    (N : ℝ) : MeasurableSet (Rim.portalSignal F a C m q N) := by
  unfold Rim.portalSignal Rim.portTest Rim.port
  apply path_measurable
  intro x
  by_cases h : x ∈ pixelSites F N ∧ x ∉ boxAround 0 (C*m*Rim.roadWidth a C m N-1)
  · simp only [mem_ofPred_eq,h.1,h.2,not_false_eq_true,true_and]
    exact (measurableSet_singleton q.1).preimage (measurable_pi_apply _)
  simp [← and_assoc,h]

theorem atlas_signal_measurable {n : ℕ} (i : ℕ) (T : Palette n) (j : Option Bool)
    (N : ℝ) : MeasurableSet (atlasSignal i T j N) := by
  let W := fun ω => (openSites ω ∩ atlasPanel T N 0) \ boxAround 0 ⌊panelStep i*N⌋₊
  have meas (x) : MeasurableSet {ω | x ∈ W ω} := by
    by_cases h : x ∈ atlasPanel T N 0 ∧ x ∉ boxAround 0 ⌊panelStep i*N⌋₊
    · simp only [W,Set.mem_sdiff,mem_inter_iff,h.1,h.2,not_false_eq_true,and_true]
      exact (measurableSet_singleton true).preimage (measurable_pi_apply _)
    simp [W,and_assoc,h]
  rcases j with _ | (_ | _) <;> exact path_measurable meas _ _

theorem exterior_measurable {k : ℕ} (f : Fin k → Site) (r : ℕ) (D : Set Site)
    (b : Bool) (x : Site) : MeasurableSet {ω | x ∈ exterior f r D b ω} := by
  by_cases h : x ∈ D ∧ x ∈ paintExterior (Finset.univ.image f) r
  · simp only [exterior,paintExteriorColor,mem_ofPred_eq,h.1,h.2,true_and]
    exact (measurableSet_singleton b).preimage (measurable_pi_apply _)
  have eq : {ω | x ∈ exterior f r D b ω} = ∅ := by
    ext ω
    simp only [exterior,paintExteriorColor,mem_ofPred_eq,← and_assoc,h,false_and,notMem_empty]
  rw [eq]; exact MeasurableSet.empty

theorem gated_measurable {k : ℕ} (f : Fin k → Site) (r : ℕ) (D P Q : Set Site)
    (b : Bool) (A : Prop) : MeasurableSet {ω | A ∧ across (exterior f r D b ω) P Q} := by
  by_cases h : A
  · simpa only [h,true_and] using path_measurable (exterior_measurable f r D b) P Q
  simp [h]

#print axioms portal_measurable
#print axioms atlas_signal_measurable
#print axioms gated_measurable
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
