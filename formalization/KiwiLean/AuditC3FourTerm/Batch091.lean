import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_39_23 : List ℕ := List.replicate 16 38
private theorem margin_39_23 : 0 < concreteMedium 39 23 ref_39_23 := by decide +kernel
theorem cert_39_23 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 23 r :=
  ⟨ref_39_23, by decide +kernel, by decide +kernel, margin_39_23⟩

private def ref_39_24 : List ℕ := List.replicate 15 38
private theorem margin_39_24 : 0 < concreteMedium 39 24 ref_39_24 := by decide +kernel
theorem cert_39_24 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 24 r :=
  ⟨ref_39_24, by decide +kernel, by decide +kernel, margin_39_24⟩

private def ref_39_25 : List ℕ := List.replicate 14 38
private theorem margin_39_25 : 0 < concreteMedium 39 25 ref_39_25 := by decide +kernel
theorem cert_39_25 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 25 r :=
  ⟨ref_39_25, by decide +kernel, by decide +kernel, margin_39_25⟩

private def ref_39_26 : List ℕ := List.replicate 13 38
private theorem margin_39_26 : 0 < concreteMedium 39 26 ref_39_26 := by decide +kernel
theorem cert_39_26 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 26 r :=
  ⟨ref_39_26, by decide +kernel, by decide +kernel, margin_39_26⟩

private def ref_39_27 : List ℕ := List.replicate 12 38
private theorem margin_39_27 : 0 < concreteMedium 39 27 ref_39_27 := by decide +kernel
theorem cert_39_27 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 27 r :=
  ⟨ref_39_27, by decide +kernel, by decide +kernel, margin_39_27⟩

private def ref_39_28 : List ℕ := List.replicate 11 38
private theorem margin_39_28 : 0 < concreteMedium 39 28 ref_39_28 := by decide +kernel
theorem cert_39_28 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 28 r :=
  ⟨ref_39_28, by decide +kernel, by decide +kernel, margin_39_28⟩

private def ref_39_29 : List ℕ := List.replicate 10 38
private theorem margin_39_29 : 0 < concreteMedium 39 29 ref_39_29 := by decide +kernel
theorem cert_39_29 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 29 r :=
  ⟨ref_39_29, by decide +kernel, by decide +kernel, margin_39_29⟩

private def ref_39_30 : List ℕ := List.replicate 9 38
private theorem margin_39_30 : 0 < concreteMedium 39 30 ref_39_30 := by decide +kernel
theorem cert_39_30 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 30 r :=
  ⟨ref_39_30, by decide +kernel, by decide +kernel, margin_39_30⟩

end KiwiLean.AuditC3
