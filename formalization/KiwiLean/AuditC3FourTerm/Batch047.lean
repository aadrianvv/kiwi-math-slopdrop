import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_29_6 : List ℕ := List.replicate 23 28
private theorem margin_29_6 : 0 < concreteMedium 29 6 ref_29_6 := by decide +kernel
theorem cert_29_6 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 6 r :=
  ⟨ref_29_6, by decide +kernel, by decide +kernel, margin_29_6⟩

private def ref_29_7 : List ℕ := List.replicate 22 28
private theorem margin_29_7 : 0 < concreteMedium 29 7 ref_29_7 := by decide +kernel
theorem cert_29_7 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 7 r :=
  ⟨ref_29_7, by decide +kernel, by decide +kernel, margin_29_7⟩

private def ref_29_8 : List ℕ := List.replicate 21 28
private theorem margin_29_8 : 0 < concreteMedium 29 8 ref_29_8 := by decide +kernel
theorem cert_29_8 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 8 r :=
  ⟨ref_29_8, by decide +kernel, by decide +kernel, margin_29_8⟩

private def ref_29_9 : List ℕ := List.replicate 20 28
private theorem margin_29_9 : 0 < concreteMedium 29 9 ref_29_9 := by decide +kernel
theorem cert_29_9 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 9 r :=
  ⟨ref_29_9, by decide +kernel, by decide +kernel, margin_29_9⟩

private def ref_29_10 : List ℕ := List.replicate 19 28
private theorem margin_29_10 : 0 < concreteMedium 29 10 ref_29_10 := by decide +kernel
theorem cert_29_10 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 10 r :=
  ⟨ref_29_10, by decide +kernel, by decide +kernel, margin_29_10⟩

private def ref_29_11 : List ℕ := List.replicate 18 28
private theorem margin_29_11 : 0 < concreteMedium 29 11 ref_29_11 := by decide +kernel
theorem cert_29_11 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 11 r :=
  ⟨ref_29_11, by decide +kernel, by decide +kernel, margin_29_11⟩

private def ref_29_12 : List ℕ := List.replicate 17 28
private theorem margin_29_12 : 0 < concreteMedium 29 12 ref_29_12 := by decide +kernel
theorem cert_29_12 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 12 r :=
  ⟨ref_29_12, by decide +kernel, by decide +kernel, margin_29_12⟩

private def ref_29_13 : List ℕ := List.replicate 16 28
private theorem margin_29_13 : 0 < concreteMedium 29 13 ref_29_13 := by decide +kernel
theorem cert_29_13 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 13 r :=
  ⟨ref_29_13, by decide +kernel, by decide +kernel, margin_29_13⟩

end KiwiLean.AuditC3
