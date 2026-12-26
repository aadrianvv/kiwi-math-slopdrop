import KiwiLean.R033.FourSingleDisk

/-! Conditional approximation on the entire small disk simultaneously
in the two orderings, with the very same cylinder on each. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

def physicalSmallTest (F : FBM (1/2)) (n : ℕ) (r : ℝ) : Set (Fin 3 → DyadicWorld F) :=
  {z | ∀ rev : Bool, orderedDegree F n rev z ∈ smallDisk n r}

theorem four_disk_approx (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ)
    {r ε : ℝ} (rp : 0 < r) (r1 : r < 1) (ep : 0 < ε) :
    ∃ (m : ℕ) (S : Set (Fin m → ℝ)), 0 < m ∧ MeasurableSet S ∧
    ∀ᶠ n in atTop,
      let V := terminalConditional F W L η (d n)
      let X := seqPrefix m ∘ ordinaryPhysicalStream F
      let E := firstWorlds F ⁻¹' ((X ⁻¹' S) ×ˢ (X ⁻¹' S))
      V.real (physicalSmallTest F (d n) r ∆ E) < ε := by
  obtain ⟨m,S,ms,small⟩ := four_single_disk F ν H m0 m2 W raw ind noise big lp η rp r1 (half_pos ep)
  refine ⟨m+1,S,Nat.succ_pos _,ms,?_⟩
  filter_upwards [small] with n hn
  intro V X E
  let : IsFiniteMeasure V := terminal_finite F W L η (d n)
  let bad (rev : Bool) := {z | ¬ (orderedDegree F (d n) rev z ∈ smallDisk (d n) r ↔
      X (orderedReplica F rev z) ∈ S)}
  have sub : physicalSmallTest F (d n) r ∆ E ⊆ bad false ∪ bad true := by
    intro z hz
    by_cases h : z ∈ bad false
    · exact Or.inl h
    right
    by_contra e
    simp only [bad,mem_ofPred_eq,not_not] at h e
    have eq : z ∈ physicalSmallTest F (d n) r ↔ z ∈ E := by
      change (∀ rev : Bool, orderedDegree F (d n) rev z ∈ smallDisk (d n) r) ↔
        X (z 0) ∈ S ∧ X (z 1) ∈ S
      constructor
      · exact fun a => ⟨h.mp (a false),e.mp (a true)⟩
      rintro ⟨b,c⟩ rev
      cases rev
      · exact h.mpr b
      exact e.mpr c
    rcases hz with g|g
    · exact g.2 (eq.mp g.1)
    exact g.2 (eq.mpr g.1)
  have pa : V.real (bad false) < ε/2 := hn false
  have pb : V.real (bad true) < ε/2 := hn true
  exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans_lt
    ((add_lt_add pa pb).trans_le (by linarith))

#print axioms four_disk_approx
end KiwiLean.R033
