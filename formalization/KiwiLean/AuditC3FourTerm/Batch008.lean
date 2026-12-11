import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_14_9 : List ℕ := List.replicate 5 13
private theorem margin_14_9 : 0 < concreteMedium 14 9 ref_14_9 := by decide +kernel
theorem cert_14_9 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 14 9 r :=
  ⟨ref_14_9, by decide +kernel, by decide +kernel, margin_14_9⟩

private def ref_14_10 : List ℕ := List.replicate 4 13
private theorem margin_14_10 : 0 < concreteMedium 14 10 ref_14_10 := by decide +kernel
theorem cert_14_10 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 14 10 r :=
  ⟨ref_14_10, by decide +kernel, by decide +kernel, margin_14_10⟩

private def ref_14_11 : List ℕ := List.replicate 3 13
private theorem margin_14_11 : 0 < concreteMedium 14 11 ref_14_11 := by decide +kernel
theorem cert_14_11 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 14 11 r :=
  ⟨ref_14_11, by decide +kernel, by decide +kernel, margin_14_11⟩

private def ref_14_12 : List ℕ := List.replicate 2 13
private theorem margin_14_12 : 0 < concreteMedium 14 12 ref_14_12 := by decide +kernel
theorem cert_14_12 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 14 12 r :=
  ⟨ref_14_12, by decide +kernel, by decide +kernel, margin_14_12⟩

private def ref_14_13 : List ℕ := List.replicate 1 13
private theorem margin_14_13 : 0 < concreteMedium 14 13 ref_14_13 := by decide +kernel
theorem cert_14_13 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 14 13 r :=
  ⟨ref_14_13, by decide +kernel, by decide +kernel, margin_14_13⟩

private def ref_15_0 : List ℕ := List.replicate 15 4
private theorem margin_15_0 : 0 < concreteMedium 15 0 ref_15_0 := by decide +kernel
theorem cert_15_0 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 0 r :=
  ⟨ref_15_0, by decide +kernel, by decide +kernel, margin_15_0⟩

private def ref_15_1 : List ℕ := List.replicate 14 4
private theorem margin_15_1 : 0 < concreteMedium 15 1 ref_15_1 := by decide +kernel
theorem cert_15_1 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 1 r :=
  ⟨ref_15_1, by decide +kernel, by decide +kernel, margin_15_1⟩

private def ref_15_2 : List ℕ := List.replicate 12 5 ++ List.replicate 1 14
private theorem margin_15_2 : 0 < concreteMedium 15 2 ref_15_2 := by decide +kernel
theorem cert_15_2 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 2 r :=
  ⟨ref_15_2, by decide +kernel, by decide +kernel, margin_15_2⟩

end KiwiLean.AuditC3
