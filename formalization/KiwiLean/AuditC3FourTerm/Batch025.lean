import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_22_5 : List ℕ := List.replicate 17 21
private theorem margin_22_5 : 0 < concreteMedium 22 5 ref_22_5 := by decide +kernel
theorem cert_22_5 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 5 r :=
  ⟨ref_22_5, by decide +kernel, by decide +kernel, margin_22_5⟩

private def ref_22_6 : List ℕ := List.replicate 16 21
private theorem margin_22_6 : 0 < concreteMedium 22 6 ref_22_6 := by decide +kernel
theorem cert_22_6 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 6 r :=
  ⟨ref_22_6, by decide +kernel, by decide +kernel, margin_22_6⟩

private def ref_22_7 : List ℕ := List.replicate 15 21
private theorem margin_22_7 : 0 < concreteMedium 22 7 ref_22_7 := by decide +kernel
theorem cert_22_7 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 7 r :=
  ⟨ref_22_7, by decide +kernel, by decide +kernel, margin_22_7⟩

private def ref_22_8 : List ℕ := List.replicate 14 21
private theorem margin_22_8 : 0 < concreteMedium 22 8 ref_22_8 := by decide +kernel
theorem cert_22_8 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 8 r :=
  ⟨ref_22_8, by decide +kernel, by decide +kernel, margin_22_8⟩

private def ref_22_9 : List ℕ := List.replicate 13 21
private theorem margin_22_9 : 0 < concreteMedium 22 9 ref_22_9 := by decide +kernel
theorem cert_22_9 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 9 r :=
  ⟨ref_22_9, by decide +kernel, by decide +kernel, margin_22_9⟩

private def ref_22_10 : List ℕ := List.replicate 12 21
private theorem margin_22_10 : 0 < concreteMedium 22 10 ref_22_10 := by decide +kernel
theorem cert_22_10 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 10 r :=
  ⟨ref_22_10, by decide +kernel, by decide +kernel, margin_22_10⟩

private def ref_22_11 : List ℕ := List.replicate 11 21
private theorem margin_22_11 : 0 < concreteMedium 22 11 ref_22_11 := by decide +kernel
theorem cert_22_11 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 11 r :=
  ⟨ref_22_11, by decide +kernel, by decide +kernel, margin_22_11⟩

private def ref_22_12 : List ℕ := List.replicate 10 21
private theorem margin_22_12 : 0 < concreteMedium 22 12 ref_22_12 := by decide +kernel
theorem cert_22_12 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 12 r :=
  ⟨ref_22_12, by decide +kernel, by decide +kernel, margin_22_12⟩

end KiwiLean.AuditC3
