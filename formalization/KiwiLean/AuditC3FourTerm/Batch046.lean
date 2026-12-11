import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_28_26 : List ℕ := List.replicate 2 27
private theorem margin_28_26 : 0 < concreteMedium 28 26 ref_28_26 := by decide +kernel
theorem cert_28_26 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 26 r :=
  ⟨ref_28_26, by decide +kernel, by decide +kernel, margin_28_26⟩

private def ref_28_27 : List ℕ := List.replicate 1 27
private theorem margin_28_27 : 0 < concreteMedium 28 27 ref_28_27 := by decide +kernel
theorem cert_28_27 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 27 r :=
  ⟨ref_28_27, by decide +kernel, by decide +kernel, margin_28_27⟩

private def ref_29_0 : List ℕ := List.replicate 27 4 ++ List.replicate 2 28
private theorem margin_29_0 : 0 < concreteMedium 29 0 ref_29_0 := by decide +kernel
theorem cert_29_0 : ∃ r : List ℕ, r.length = 29 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 0 r :=
  ⟨ref_29_0, by decide +kernel, by decide +kernel, margin_29_0⟩

private def ref_29_1 : List ℕ := List.replicate 14 4 ++ List.replicate 3 5 ++ List.replicate 11 28
private theorem margin_29_1 : 0 < concreteMedium 29 1 ref_29_1 := by decide +kernel
theorem cert_29_1 : ∃ r : List ℕ, r.length = 28 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 1 r :=
  ⟨ref_29_1, by decide +kernel, by decide +kernel, margin_29_1⟩

private def ref_29_2 : List ℕ := List.replicate 11 5 ++ List.replicate 2 9 ++ List.replicate 14 28
private theorem margin_29_2 : 0 < concreteMedium 29 2 ref_29_2 := by decide +kernel
theorem cert_29_2 : ∃ r : List ℕ, r.length = 27 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 2 r :=
  ⟨ref_29_2, by decide +kernel, by decide +kernel, margin_29_2⟩

private def ref_29_3 : List ℕ := List.replicate 11 9 ++ List.replicate 15 28
private theorem margin_29_3 : 0 < concreteMedium 29 3 ref_29_3 := by decide +kernel
theorem cert_29_3 : ∃ r : List ℕ, r.length = 26 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 3 r :=
  ⟨ref_29_3, by decide +kernel, by decide +kernel, margin_29_3⟩

private def ref_29_4 : List ℕ := List.replicate 25 28
private theorem margin_29_4 : 0 < concreteMedium 29 4 ref_29_4 := by decide +kernel
theorem cert_29_4 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 4 r :=
  ⟨ref_29_4, by decide +kernel, by decide +kernel, margin_29_4⟩

private def ref_29_5 : List ℕ := List.replicate 24 28
private theorem margin_29_5 : 0 < concreteMedium 29 5 ref_29_5 := by decide +kernel
theorem cert_29_5 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 5 r :=
  ⟨ref_29_5, by decide +kernel, by decide +kernel, margin_29_5⟩

end KiwiLean.AuditC3
