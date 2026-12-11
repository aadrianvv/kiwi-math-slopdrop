import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_32_20 : List ℕ := List.replicate 12 31
private theorem margin_32_20 : 0 < concreteMedium 32 20 ref_32_20 := by decide +kernel
theorem cert_32_20 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 20 r :=
  ⟨ref_32_20, by decide +kernel, by decide +kernel, margin_32_20⟩

private def ref_32_21 : List ℕ := List.replicate 11 31
private theorem margin_32_21 : 0 < concreteMedium 32 21 ref_32_21 := by decide +kernel
theorem cert_32_21 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 21 r :=
  ⟨ref_32_21, by decide +kernel, by decide +kernel, margin_32_21⟩

private def ref_32_22 : List ℕ := List.replicate 10 31
private theorem margin_32_22 : 0 < concreteMedium 32 22 ref_32_22 := by decide +kernel
theorem cert_32_22 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 22 r :=
  ⟨ref_32_22, by decide +kernel, by decide +kernel, margin_32_22⟩

private def ref_32_23 : List ℕ := List.replicate 9 31
private theorem margin_32_23 : 0 < concreteMedium 32 23 ref_32_23 := by decide +kernel
theorem cert_32_23 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 23 r :=
  ⟨ref_32_23, by decide +kernel, by decide +kernel, margin_32_23⟩

private def ref_32_24 : List ℕ := List.replicate 8 31
private theorem margin_32_24 : 0 < concreteMedium 32 24 ref_32_24 := by decide +kernel
theorem cert_32_24 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 24 r :=
  ⟨ref_32_24, by decide +kernel, by decide +kernel, margin_32_24⟩

private def ref_32_25 : List ℕ := List.replicate 7 31
private theorem margin_32_25 : 0 < concreteMedium 32 25 ref_32_25 := by decide +kernel
theorem cert_32_25 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 25 r :=
  ⟨ref_32_25, by decide +kernel, by decide +kernel, margin_32_25⟩

private def ref_32_26 : List ℕ := List.replicate 6 31
private theorem margin_32_26 : 0 < concreteMedium 32 26 ref_32_26 := by decide +kernel
theorem cert_32_26 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 26 r :=
  ⟨ref_32_26, by decide +kernel, by decide +kernel, margin_32_26⟩

private def ref_32_27 : List ℕ := List.replicate 5 31
private theorem margin_32_27 : 0 < concreteMedium 32 27 ref_32_27 := by decide +kernel
theorem cert_32_27 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 27 r :=
  ⟨ref_32_27, by decide +kernel, by decide +kernel, margin_32_27⟩

end KiwiLean.AuditC3
