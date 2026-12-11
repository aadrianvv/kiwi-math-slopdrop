import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_37_18 : List ℕ := List.replicate 19 36
private theorem margin_37_18 : 0 < concreteMedium 37 18 ref_37_18 := by decide +kernel
theorem cert_37_18 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 18 r :=
  ⟨ref_37_18, by decide +kernel, by decide +kernel, margin_37_18⟩

private def ref_37_19 : List ℕ := List.replicate 18 36
private theorem margin_37_19 : 0 < concreteMedium 37 19 ref_37_19 := by decide +kernel
theorem cert_37_19 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 19 r :=
  ⟨ref_37_19, by decide +kernel, by decide +kernel, margin_37_19⟩

private def ref_37_20 : List ℕ := List.replicate 17 36
private theorem margin_37_20 : 0 < concreteMedium 37 20 ref_37_20 := by decide +kernel
theorem cert_37_20 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 20 r :=
  ⟨ref_37_20, by decide +kernel, by decide +kernel, margin_37_20⟩

private def ref_37_21 : List ℕ := List.replicate 16 36
private theorem margin_37_21 : 0 < concreteMedium 37 21 ref_37_21 := by decide +kernel
theorem cert_37_21 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 21 r :=
  ⟨ref_37_21, by decide +kernel, by decide +kernel, margin_37_21⟩

private def ref_37_22 : List ℕ := List.replicate 15 36
private theorem margin_37_22 : 0 < concreteMedium 37 22 ref_37_22 := by decide +kernel
theorem cert_37_22 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 22 r :=
  ⟨ref_37_22, by decide +kernel, by decide +kernel, margin_37_22⟩

private def ref_37_23 : List ℕ := List.replicate 14 36
private theorem margin_37_23 : 0 < concreteMedium 37 23 ref_37_23 := by decide +kernel
theorem cert_37_23 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 23 r :=
  ⟨ref_37_23, by decide +kernel, by decide +kernel, margin_37_23⟩

private def ref_37_24 : List ℕ := List.replicate 13 36
private theorem margin_37_24 : 0 < concreteMedium 37 24 ref_37_24 := by decide +kernel
theorem cert_37_24 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 24 r :=
  ⟨ref_37_24, by decide +kernel, by decide +kernel, margin_37_24⟩

private def ref_37_25 : List ℕ := List.replicate 12 36
private theorem margin_37_25 : 0 < concreteMedium 37 25 ref_37_25 := by decide +kernel
theorem cert_37_25 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 25 r :=
  ⟨ref_37_25, by decide +kernel, by decide +kernel, margin_37_25⟩

end KiwiLean.AuditC3
