import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_39_7 : List ℕ := List.replicate 32 38
private theorem margin_39_7 : 0 < concreteMedium 39 7 ref_39_7 := by decide +kernel
theorem cert_39_7 : ∃ r : List ℕ, r.length = 32 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 7 r :=
  ⟨ref_39_7, by decide +kernel, by decide +kernel, margin_39_7⟩

private def ref_39_8 : List ℕ := List.replicate 31 38
private theorem margin_39_8 : 0 < concreteMedium 39 8 ref_39_8 := by decide +kernel
theorem cert_39_8 : ∃ r : List ℕ, r.length = 31 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 8 r :=
  ⟨ref_39_8, by decide +kernel, by decide +kernel, margin_39_8⟩

private def ref_39_9 : List ℕ := List.replicate 30 38
private theorem margin_39_9 : 0 < concreteMedium 39 9 ref_39_9 := by decide +kernel
theorem cert_39_9 : ∃ r : List ℕ, r.length = 30 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 9 r :=
  ⟨ref_39_9, by decide +kernel, by decide +kernel, margin_39_9⟩

private def ref_39_10 : List ℕ := List.replicate 29 38
private theorem margin_39_10 : 0 < concreteMedium 39 10 ref_39_10 := by decide +kernel
theorem cert_39_10 : ∃ r : List ℕ, r.length = 29 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 10 r :=
  ⟨ref_39_10, by decide +kernel, by decide +kernel, margin_39_10⟩

private def ref_39_11 : List ℕ := List.replicate 28 38
private theorem margin_39_11 : 0 < concreteMedium 39 11 ref_39_11 := by decide +kernel
theorem cert_39_11 : ∃ r : List ℕ, r.length = 28 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 11 r :=
  ⟨ref_39_11, by decide +kernel, by decide +kernel, margin_39_11⟩

private def ref_39_12 : List ℕ := List.replicate 27 38
private theorem margin_39_12 : 0 < concreteMedium 39 12 ref_39_12 := by decide +kernel
theorem cert_39_12 : ∃ r : List ℕ, r.length = 27 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 12 r :=
  ⟨ref_39_12, by decide +kernel, by decide +kernel, margin_39_12⟩

private def ref_39_13 : List ℕ := List.replicate 26 38
private theorem margin_39_13 : 0 < concreteMedium 39 13 ref_39_13 := by decide +kernel
theorem cert_39_13 : ∃ r : List ℕ, r.length = 26 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 13 r :=
  ⟨ref_39_13, by decide +kernel, by decide +kernel, margin_39_13⟩

private def ref_39_14 : List ℕ := List.replicate 25 38
private theorem margin_39_14 : 0 < concreteMedium 39 14 ref_39_14 := by decide +kernel
theorem cert_39_14 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 14 r :=
  ⟨ref_39_14, by decide +kernel, by decide +kernel, margin_39_14⟩

end KiwiLean.AuditC3
