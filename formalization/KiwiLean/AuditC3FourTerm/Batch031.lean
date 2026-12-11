import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_24_8 : List ℕ := List.replicate 16 23
private theorem margin_24_8 : 0 < concreteMedium 24 8 ref_24_8 := by decide +kernel
theorem cert_24_8 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 8 r :=
  ⟨ref_24_8, by decide +kernel, by decide +kernel, margin_24_8⟩

private def ref_24_9 : List ℕ := List.replicate 15 23
private theorem margin_24_9 : 0 < concreteMedium 24 9 ref_24_9 := by decide +kernel
theorem cert_24_9 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 9 r :=
  ⟨ref_24_9, by decide +kernel, by decide +kernel, margin_24_9⟩

private def ref_24_10 : List ℕ := List.replicate 14 23
private theorem margin_24_10 : 0 < concreteMedium 24 10 ref_24_10 := by decide +kernel
theorem cert_24_10 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 10 r :=
  ⟨ref_24_10, by decide +kernel, by decide +kernel, margin_24_10⟩

private def ref_24_11 : List ℕ := List.replicate 13 23
private theorem margin_24_11 : 0 < concreteMedium 24 11 ref_24_11 := by decide +kernel
theorem cert_24_11 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 11 r :=
  ⟨ref_24_11, by decide +kernel, by decide +kernel, margin_24_11⟩

private def ref_24_12 : List ℕ := List.replicate 12 23
private theorem margin_24_12 : 0 < concreteMedium 24 12 ref_24_12 := by decide +kernel
theorem cert_24_12 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 12 r :=
  ⟨ref_24_12, by decide +kernel, by decide +kernel, margin_24_12⟩

private def ref_24_13 : List ℕ := List.replicate 11 23
private theorem margin_24_13 : 0 < concreteMedium 24 13 ref_24_13 := by decide +kernel
theorem cert_24_13 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 13 r :=
  ⟨ref_24_13, by decide +kernel, by decide +kernel, margin_24_13⟩

private def ref_24_14 : List ℕ := List.replicate 10 23
private theorem margin_24_14 : 0 < concreteMedium 24 14 ref_24_14 := by decide +kernel
theorem cert_24_14 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 14 r :=
  ⟨ref_24_14, by decide +kernel, by decide +kernel, margin_24_14⟩

private def ref_24_15 : List ℕ := List.replicate 9 23
private theorem margin_24_15 : 0 < concreteMedium 24 15 ref_24_15 := by decide +kernel
theorem cert_24_15 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 15 r :=
  ⟨ref_24_15, by decide +kernel, by decide +kernel, margin_24_15⟩

end KiwiLean.AuditC3
