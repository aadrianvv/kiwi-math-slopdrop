import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_28_18 : List ℕ := List.replicate 10 27
private theorem margin_28_18 : 0 < concreteMedium 28 18 ref_28_18 := by decide +kernel
theorem cert_28_18 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 18 r :=
  ⟨ref_28_18, by decide +kernel, by decide +kernel, margin_28_18⟩

private def ref_28_19 : List ℕ := List.replicate 9 27
private theorem margin_28_19 : 0 < concreteMedium 28 19 ref_28_19 := by decide +kernel
theorem cert_28_19 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 19 r :=
  ⟨ref_28_19, by decide +kernel, by decide +kernel, margin_28_19⟩

private def ref_28_20 : List ℕ := List.replicate 8 27
private theorem margin_28_20 : 0 < concreteMedium 28 20 ref_28_20 := by decide +kernel
theorem cert_28_20 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 20 r :=
  ⟨ref_28_20, by decide +kernel, by decide +kernel, margin_28_20⟩

private def ref_28_21 : List ℕ := List.replicate 7 27
private theorem margin_28_21 : 0 < concreteMedium 28 21 ref_28_21 := by decide +kernel
theorem cert_28_21 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 21 r :=
  ⟨ref_28_21, by decide +kernel, by decide +kernel, margin_28_21⟩

private def ref_28_22 : List ℕ := List.replicate 6 27
private theorem margin_28_22 : 0 < concreteMedium 28 22 ref_28_22 := by decide +kernel
theorem cert_28_22 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 22 r :=
  ⟨ref_28_22, by decide +kernel, by decide +kernel, margin_28_22⟩

private def ref_28_23 : List ℕ := List.replicate 5 27
private theorem margin_28_23 : 0 < concreteMedium 28 23 ref_28_23 := by decide +kernel
theorem cert_28_23 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 23 r :=
  ⟨ref_28_23, by decide +kernel, by decide +kernel, margin_28_23⟩

private def ref_28_24 : List ℕ := List.replicate 4 27
private theorem margin_28_24 : 0 < concreteMedium 28 24 ref_28_24 := by decide +kernel
theorem cert_28_24 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 24 r :=
  ⟨ref_28_24, by decide +kernel, by decide +kernel, margin_28_24⟩

private def ref_28_25 : List ℕ := List.replicate 3 27
private theorem margin_28_25 : 0 < concreteMedium 28 25 ref_28_25 := by decide +kernel
theorem cert_28_25 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 25 r :=
  ⟨ref_28_25, by decide +kernel, by decide +kernel, margin_28_25⟩

end KiwiLean.AuditC3
