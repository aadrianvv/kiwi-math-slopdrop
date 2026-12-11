import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_23_7 : List ℕ := List.replicate 16 22
private theorem margin_23_7 : 0 < concreteMedium 23 7 ref_23_7 := by decide +kernel
theorem cert_23_7 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 7 r :=
  ⟨ref_23_7, by decide +kernel, by decide +kernel, margin_23_7⟩

private def ref_23_8 : List ℕ := List.replicate 15 22
private theorem margin_23_8 : 0 < concreteMedium 23 8 ref_23_8 := by decide +kernel
theorem cert_23_8 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 8 r :=
  ⟨ref_23_8, by decide +kernel, by decide +kernel, margin_23_8⟩

private def ref_23_9 : List ℕ := List.replicate 14 22
private theorem margin_23_9 : 0 < concreteMedium 23 9 ref_23_9 := by decide +kernel
theorem cert_23_9 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 9 r :=
  ⟨ref_23_9, by decide +kernel, by decide +kernel, margin_23_9⟩

private def ref_23_10 : List ℕ := List.replicate 13 22
private theorem margin_23_10 : 0 < concreteMedium 23 10 ref_23_10 := by decide +kernel
theorem cert_23_10 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 10 r :=
  ⟨ref_23_10, by decide +kernel, by decide +kernel, margin_23_10⟩

private def ref_23_11 : List ℕ := List.replicate 12 22
private theorem margin_23_11 : 0 < concreteMedium 23 11 ref_23_11 := by decide +kernel
theorem cert_23_11 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 11 r :=
  ⟨ref_23_11, by decide +kernel, by decide +kernel, margin_23_11⟩

private def ref_23_12 : List ℕ := List.replicate 11 22
private theorem margin_23_12 : 0 < concreteMedium 23 12 ref_23_12 := by decide +kernel
theorem cert_23_12 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 12 r :=
  ⟨ref_23_12, by decide +kernel, by decide +kernel, margin_23_12⟩

private def ref_23_13 : List ℕ := List.replicate 10 22
private theorem margin_23_13 : 0 < concreteMedium 23 13 ref_23_13 := by decide +kernel
theorem cert_23_13 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 13 r :=
  ⟨ref_23_13, by decide +kernel, by decide +kernel, margin_23_13⟩

private def ref_23_14 : List ℕ := List.replicate 9 22
private theorem margin_23_14 : 0 < concreteMedium 23 14 ref_23_14 := by decide +kernel
theorem cert_23_14 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 14 r :=
  ⟨ref_23_14, by decide +kernel, by decide +kernel, margin_23_14⟩

end KiwiLean.AuditC3
