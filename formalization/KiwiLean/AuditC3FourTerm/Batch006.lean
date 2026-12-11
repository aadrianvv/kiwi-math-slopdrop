import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_13_6 : List ℕ := List.replicate 7 12
private theorem margin_13_6 : 0 < concreteMedium 13 6 ref_13_6 := by decide +kernel
theorem cert_13_6 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 13 6 r :=
  ⟨ref_13_6, by decide +kernel, by decide +kernel, margin_13_6⟩

private def ref_13_7 : List ℕ := List.replicate 6 12
private theorem margin_13_7 : 0 < concreteMedium 13 7 ref_13_7 := by decide +kernel
theorem cert_13_7 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 13 7 r :=
  ⟨ref_13_7, by decide +kernel, by decide +kernel, margin_13_7⟩

private def ref_13_8 : List ℕ := List.replicate 5 12
private theorem margin_13_8 : 0 < concreteMedium 13 8 ref_13_8 := by decide +kernel
theorem cert_13_8 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 13 8 r :=
  ⟨ref_13_8, by decide +kernel, by decide +kernel, margin_13_8⟩

private def ref_13_9 : List ℕ := List.replicate 4 12
private theorem margin_13_9 : 0 < concreteMedium 13 9 ref_13_9 := by decide +kernel
theorem cert_13_9 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 13 9 r :=
  ⟨ref_13_9, by decide +kernel, by decide +kernel, margin_13_9⟩

private def ref_13_10 : List ℕ := List.replicate 3 12
private theorem margin_13_10 : 0 < concreteMedium 13 10 ref_13_10 := by decide +kernel
theorem cert_13_10 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 13 10 r :=
  ⟨ref_13_10, by decide +kernel, by decide +kernel, margin_13_10⟩

private def ref_13_11 : List ℕ := List.replicate 2 12
private theorem margin_13_11 : 0 < concreteMedium 13 11 ref_13_11 := by decide +kernel
theorem cert_13_11 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 13 11 r :=
  ⟨ref_13_11, by decide +kernel, by decide +kernel, margin_13_11⟩

private def ref_13_12 : List ℕ := List.replicate 1 12
private theorem margin_13_12 : 0 < concreteMedium 13 12 ref_13_12 := by decide +kernel
theorem cert_13_12 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 13 12 r :=
  ⟨ref_13_12, by decide +kernel, by decide +kernel, margin_13_12⟩

private def ref_14_0 : List ℕ := List.replicate 14 4
private theorem margin_14_0 : 0 < concreteMedium 14 0 ref_14_0 := by decide +kernel
theorem cert_14_0 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 14 0 r :=
  ⟨ref_14_0, by decide +kernel, by decide +kernel, margin_14_0⟩

end KiwiLean.AuditC3
