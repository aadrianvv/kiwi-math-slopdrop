import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_36_22 : List ℕ := List.replicate 14 35
private theorem margin_36_22 : 0 < concreteMedium 36 22 ref_36_22 := by decide +kernel
theorem cert_36_22 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 22 r :=
  ⟨ref_36_22, by decide +kernel, by decide +kernel, margin_36_22⟩

private def ref_36_23 : List ℕ := List.replicate 13 35
private theorem margin_36_23 : 0 < concreteMedium 36 23 ref_36_23 := by decide +kernel
theorem cert_36_23 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 23 r :=
  ⟨ref_36_23, by decide +kernel, by decide +kernel, margin_36_23⟩

private def ref_36_24 : List ℕ := List.replicate 12 35
private theorem margin_36_24 : 0 < concreteMedium 36 24 ref_36_24 := by decide +kernel
theorem cert_36_24 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 24 r :=
  ⟨ref_36_24, by decide +kernel, by decide +kernel, margin_36_24⟩

private def ref_36_25 : List ℕ := List.replicate 11 35
private theorem margin_36_25 : 0 < concreteMedium 36 25 ref_36_25 := by decide +kernel
theorem cert_36_25 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 25 r :=
  ⟨ref_36_25, by decide +kernel, by decide +kernel, margin_36_25⟩

private def ref_36_26 : List ℕ := List.replicate 10 35
private theorem margin_36_26 : 0 < concreteMedium 36 26 ref_36_26 := by decide +kernel
theorem cert_36_26 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 26 r :=
  ⟨ref_36_26, by decide +kernel, by decide +kernel, margin_36_26⟩

private def ref_36_27 : List ℕ := List.replicate 9 35
private theorem margin_36_27 : 0 < concreteMedium 36 27 ref_36_27 := by decide +kernel
theorem cert_36_27 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 27 r :=
  ⟨ref_36_27, by decide +kernel, by decide +kernel, margin_36_27⟩

private def ref_36_28 : List ℕ := List.replicate 8 35
private theorem margin_36_28 : 0 < concreteMedium 36 28 ref_36_28 := by decide +kernel
theorem cert_36_28 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 28 r :=
  ⟨ref_36_28, by decide +kernel, by decide +kernel, margin_36_28⟩

private def ref_36_29 : List ℕ := List.replicate 7 35
private theorem margin_36_29 : 0 < concreteMedium 36 29 ref_36_29 := by decide +kernel
theorem cert_36_29 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 29 r :=
  ⟨ref_36_29, by decide +kernel, by decide +kernel, margin_36_29⟩

end KiwiLean.AuditC3
