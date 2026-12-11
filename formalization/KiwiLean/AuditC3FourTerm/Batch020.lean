import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_20_6 : List ℕ := List.replicate 14 19
private theorem margin_20_6 : 0 < concreteMedium 20 6 ref_20_6 := by decide +kernel
theorem cert_20_6 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 6 r :=
  ⟨ref_20_6, by decide +kernel, by decide +kernel, margin_20_6⟩

private def ref_20_7 : List ℕ := List.replicate 13 19
private theorem margin_20_7 : 0 < concreteMedium 20 7 ref_20_7 := by decide +kernel
theorem cert_20_7 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 7 r :=
  ⟨ref_20_7, by decide +kernel, by decide +kernel, margin_20_7⟩

private def ref_20_8 : List ℕ := List.replicate 12 19
private theorem margin_20_8 : 0 < concreteMedium 20 8 ref_20_8 := by decide +kernel
theorem cert_20_8 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 8 r :=
  ⟨ref_20_8, by decide +kernel, by decide +kernel, margin_20_8⟩

private def ref_20_9 : List ℕ := List.replicate 11 19
private theorem margin_20_9 : 0 < concreteMedium 20 9 ref_20_9 := by decide +kernel
theorem cert_20_9 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 9 r :=
  ⟨ref_20_9, by decide +kernel, by decide +kernel, margin_20_9⟩

private def ref_20_10 : List ℕ := List.replicate 10 19
private theorem margin_20_10 : 0 < concreteMedium 20 10 ref_20_10 := by decide +kernel
theorem cert_20_10 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 10 r :=
  ⟨ref_20_10, by decide +kernel, by decide +kernel, margin_20_10⟩

private def ref_20_11 : List ℕ := List.replicate 9 19
private theorem margin_20_11 : 0 < concreteMedium 20 11 ref_20_11 := by decide +kernel
theorem cert_20_11 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 11 r :=
  ⟨ref_20_11, by decide +kernel, by decide +kernel, margin_20_11⟩

private def ref_20_12 : List ℕ := List.replicate 8 19
private theorem margin_20_12 : 0 < concreteMedium 20 12 ref_20_12 := by decide +kernel
theorem cert_20_12 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 12 r :=
  ⟨ref_20_12, by decide +kernel, by decide +kernel, margin_20_12⟩

private def ref_20_13 : List ℕ := List.replicate 7 19
private theorem margin_20_13 : 0 < concreteMedium 20 13 ref_20_13 := by decide +kernel
theorem cert_20_13 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 13 r :=
  ⟨ref_20_13, by decide +kernel, by decide +kernel, margin_20_13⟩

end KiwiLean.AuditC3
