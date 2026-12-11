import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_31_19 : List ℕ := List.replicate 12 30
private theorem margin_31_19 : 0 < concreteMedium 31 19 ref_31_19 := by decide +kernel
theorem cert_31_19 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 19 r :=
  ⟨ref_31_19, by decide +kernel, by decide +kernel, margin_31_19⟩

private def ref_31_20 : List ℕ := List.replicate 11 30
private theorem margin_31_20 : 0 < concreteMedium 31 20 ref_31_20 := by decide +kernel
theorem cert_31_20 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 20 r :=
  ⟨ref_31_20, by decide +kernel, by decide +kernel, margin_31_20⟩

private def ref_31_21 : List ℕ := List.replicate 10 30
private theorem margin_31_21 : 0 < concreteMedium 31 21 ref_31_21 := by decide +kernel
theorem cert_31_21 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 21 r :=
  ⟨ref_31_21, by decide +kernel, by decide +kernel, margin_31_21⟩

private def ref_31_22 : List ℕ := List.replicate 9 30
private theorem margin_31_22 : 0 < concreteMedium 31 22 ref_31_22 := by decide +kernel
theorem cert_31_22 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 22 r :=
  ⟨ref_31_22, by decide +kernel, by decide +kernel, margin_31_22⟩

private def ref_31_23 : List ℕ := List.replicate 8 30
private theorem margin_31_23 : 0 < concreteMedium 31 23 ref_31_23 := by decide +kernel
theorem cert_31_23 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 23 r :=
  ⟨ref_31_23, by decide +kernel, by decide +kernel, margin_31_23⟩

private def ref_31_24 : List ℕ := List.replicate 7 30
private theorem margin_31_24 : 0 < concreteMedium 31 24 ref_31_24 := by decide +kernel
theorem cert_31_24 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 24 r :=
  ⟨ref_31_24, by decide +kernel, by decide +kernel, margin_31_24⟩

private def ref_31_25 : List ℕ := List.replicate 6 30
private theorem margin_31_25 : 0 < concreteMedium 31 25 ref_31_25 := by decide +kernel
theorem cert_31_25 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 25 r :=
  ⟨ref_31_25, by decide +kernel, by decide +kernel, margin_31_25⟩

private def ref_31_26 : List ℕ := List.replicate 5 30
private theorem margin_31_26 : 0 < concreteMedium 31 26 ref_31_26 := by decide +kernel
theorem cert_31_26 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 26 r :=
  ⟨ref_31_26, by decide +kernel, by decide +kernel, margin_31_26⟩

end KiwiLean.AuditC3
