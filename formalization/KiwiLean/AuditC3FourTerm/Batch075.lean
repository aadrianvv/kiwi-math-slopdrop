import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_36_6 : List ℕ := List.replicate 30 35
private theorem margin_36_6 : 0 < concreteMedium 36 6 ref_36_6 := by decide +kernel
theorem cert_36_6 : ∃ r : List ℕ, r.length = 30 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 6 r :=
  ⟨ref_36_6, by decide +kernel, by decide +kernel, margin_36_6⟩

private def ref_36_7 : List ℕ := List.replicate 29 35
private theorem margin_36_7 : 0 < concreteMedium 36 7 ref_36_7 := by decide +kernel
theorem cert_36_7 : ∃ r : List ℕ, r.length = 29 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 7 r :=
  ⟨ref_36_7, by decide +kernel, by decide +kernel, margin_36_7⟩

private def ref_36_8 : List ℕ := List.replicate 28 35
private theorem margin_36_8 : 0 < concreteMedium 36 8 ref_36_8 := by decide +kernel
theorem cert_36_8 : ∃ r : List ℕ, r.length = 28 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 8 r :=
  ⟨ref_36_8, by decide +kernel, by decide +kernel, margin_36_8⟩

private def ref_36_9 : List ℕ := List.replicate 27 35
private theorem margin_36_9 : 0 < concreteMedium 36 9 ref_36_9 := by decide +kernel
theorem cert_36_9 : ∃ r : List ℕ, r.length = 27 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 9 r :=
  ⟨ref_36_9, by decide +kernel, by decide +kernel, margin_36_9⟩

private def ref_36_10 : List ℕ := List.replicate 26 35
private theorem margin_36_10 : 0 < concreteMedium 36 10 ref_36_10 := by decide +kernel
theorem cert_36_10 : ∃ r : List ℕ, r.length = 26 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 10 r :=
  ⟨ref_36_10, by decide +kernel, by decide +kernel, margin_36_10⟩

private def ref_36_11 : List ℕ := List.replicate 25 35
private theorem margin_36_11 : 0 < concreteMedium 36 11 ref_36_11 := by decide +kernel
theorem cert_36_11 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 11 r :=
  ⟨ref_36_11, by decide +kernel, by decide +kernel, margin_36_11⟩

private def ref_36_12 : List ℕ := List.replicate 24 35
private theorem margin_36_12 : 0 < concreteMedium 36 12 ref_36_12 := by decide +kernel
theorem cert_36_12 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 12 r :=
  ⟨ref_36_12, by decide +kernel, by decide +kernel, margin_36_12⟩

private def ref_36_13 : List ℕ := List.replicate 23 35
private theorem margin_36_13 : 0 < concreteMedium 36 13 ref_36_13 := by decide +kernel
theorem cert_36_13 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 13 r :=
  ⟨ref_36_13, by decide +kernel, by decide +kernel, margin_36_13⟩

end KiwiLean.AuditC3
