import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_16_4 : List ℕ := List.replicate 12 15
private theorem margin_16_4 : 0 < concreteMedium 16 4 ref_16_4 := by decide +kernel
theorem cert_16_4 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 4 r :=
  ⟨ref_16_4, by decide +kernel, by decide +kernel, margin_16_4⟩

private def ref_16_5 : List ℕ := List.replicate 11 15
private theorem margin_16_5 : 0 < concreteMedium 16 5 ref_16_5 := by decide +kernel
theorem cert_16_5 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 5 r :=
  ⟨ref_16_5, by decide +kernel, by decide +kernel, margin_16_5⟩

private def ref_16_6 : List ℕ := List.replicate 10 15
private theorem margin_16_6 : 0 < concreteMedium 16 6 ref_16_6 := by decide +kernel
theorem cert_16_6 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 6 r :=
  ⟨ref_16_6, by decide +kernel, by decide +kernel, margin_16_6⟩

private def ref_16_7 : List ℕ := List.replicate 9 15
private theorem margin_16_7 : 0 < concreteMedium 16 7 ref_16_7 := by decide +kernel
theorem cert_16_7 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 7 r :=
  ⟨ref_16_7, by decide +kernel, by decide +kernel, margin_16_7⟩

private def ref_16_8 : List ℕ := List.replicate 8 15
private theorem margin_16_8 : 0 < concreteMedium 16 8 ref_16_8 := by decide +kernel
theorem cert_16_8 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 8 r :=
  ⟨ref_16_8, by decide +kernel, by decide +kernel, margin_16_8⟩

private def ref_16_9 : List ℕ := List.replicate 7 15
private theorem margin_16_9 : 0 < concreteMedium 16 9 ref_16_9 := by decide +kernel
theorem cert_16_9 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 9 r :=
  ⟨ref_16_9, by decide +kernel, by decide +kernel, margin_16_9⟩

private def ref_16_10 : List ℕ := List.replicate 6 15
private theorem margin_16_10 : 0 < concreteMedium 16 10 ref_16_10 := by decide +kernel
theorem cert_16_10 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 10 r :=
  ⟨ref_16_10, by decide +kernel, by decide +kernel, margin_16_10⟩

private def ref_16_11 : List ℕ := List.replicate 5 15
private theorem margin_16_11 : 0 < concreteMedium 16 11 ref_16_11 := by decide +kernel
theorem cert_16_11 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 11 r :=
  ⟨ref_16_11, by decide +kernel, by decide +kernel, margin_16_11⟩

end KiwiLean.AuditC3
