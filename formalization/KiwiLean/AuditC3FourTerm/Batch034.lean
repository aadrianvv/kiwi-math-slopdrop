import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_25_8 : List ℕ := List.replicate 17 24
private theorem margin_25_8 : 0 < concreteMedium 25 8 ref_25_8 := by decide +kernel
theorem cert_25_8 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 8 r :=
  ⟨ref_25_8, by decide +kernel, by decide +kernel, margin_25_8⟩

private def ref_25_9 : List ℕ := List.replicate 16 24
private theorem margin_25_9 : 0 < concreteMedium 25 9 ref_25_9 := by decide +kernel
theorem cert_25_9 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 9 r :=
  ⟨ref_25_9, by decide +kernel, by decide +kernel, margin_25_9⟩

private def ref_25_10 : List ℕ := List.replicate 15 24
private theorem margin_25_10 : 0 < concreteMedium 25 10 ref_25_10 := by decide +kernel
theorem cert_25_10 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 10 r :=
  ⟨ref_25_10, by decide +kernel, by decide +kernel, margin_25_10⟩

private def ref_25_11 : List ℕ := List.replicate 14 24
private theorem margin_25_11 : 0 < concreteMedium 25 11 ref_25_11 := by decide +kernel
theorem cert_25_11 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 11 r :=
  ⟨ref_25_11, by decide +kernel, by decide +kernel, margin_25_11⟩

private def ref_25_12 : List ℕ := List.replicate 13 24
private theorem margin_25_12 : 0 < concreteMedium 25 12 ref_25_12 := by decide +kernel
theorem cert_25_12 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 12 r :=
  ⟨ref_25_12, by decide +kernel, by decide +kernel, margin_25_12⟩

private def ref_25_13 : List ℕ := List.replicate 12 24
private theorem margin_25_13 : 0 < concreteMedium 25 13 ref_25_13 := by decide +kernel
theorem cert_25_13 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 13 r :=
  ⟨ref_25_13, by decide +kernel, by decide +kernel, margin_25_13⟩

private def ref_25_14 : List ℕ := List.replicate 11 24
private theorem margin_25_14 : 0 < concreteMedium 25 14 ref_25_14 := by decide +kernel
theorem cert_25_14 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 14 r :=
  ⟨ref_25_14, by decide +kernel, by decide +kernel, margin_25_14⟩

private def ref_25_15 : List ℕ := List.replicate 10 24
private theorem margin_25_15 : 0 < concreteMedium 25 15 ref_25_15 := by decide +kernel
theorem cert_25_15 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 15 r :=
  ⟨ref_25_15, by decide +kernel, by decide +kernel, margin_25_15⟩

end KiwiLean.AuditC3
