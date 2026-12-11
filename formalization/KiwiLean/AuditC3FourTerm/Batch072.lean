import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_35_17 : List ℕ := List.replicate 18 34
private theorem margin_35_17 : 0 < concreteMedium 35 17 ref_35_17 := by decide +kernel
theorem cert_35_17 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 17 r :=
  ⟨ref_35_17, by decide +kernel, by decide +kernel, margin_35_17⟩

private def ref_35_18 : List ℕ := List.replicate 17 34
private theorem margin_35_18 : 0 < concreteMedium 35 18 ref_35_18 := by decide +kernel
theorem cert_35_18 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 18 r :=
  ⟨ref_35_18, by decide +kernel, by decide +kernel, margin_35_18⟩

private def ref_35_19 : List ℕ := List.replicate 16 34
private theorem margin_35_19 : 0 < concreteMedium 35 19 ref_35_19 := by decide +kernel
theorem cert_35_19 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 19 r :=
  ⟨ref_35_19, by decide +kernel, by decide +kernel, margin_35_19⟩

private def ref_35_20 : List ℕ := List.replicate 15 34
private theorem margin_35_20 : 0 < concreteMedium 35 20 ref_35_20 := by decide +kernel
theorem cert_35_20 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 20 r :=
  ⟨ref_35_20, by decide +kernel, by decide +kernel, margin_35_20⟩

private def ref_35_21 : List ℕ := List.replicate 14 34
private theorem margin_35_21 : 0 < concreteMedium 35 21 ref_35_21 := by decide +kernel
theorem cert_35_21 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 21 r :=
  ⟨ref_35_21, by decide +kernel, by decide +kernel, margin_35_21⟩

private def ref_35_22 : List ℕ := List.replicate 13 34
private theorem margin_35_22 : 0 < concreteMedium 35 22 ref_35_22 := by decide +kernel
theorem cert_35_22 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 22 r :=
  ⟨ref_35_22, by decide +kernel, by decide +kernel, margin_35_22⟩

private def ref_35_23 : List ℕ := List.replicate 12 34
private theorem margin_35_23 : 0 < concreteMedium 35 23 ref_35_23 := by decide +kernel
theorem cert_35_23 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 23 r :=
  ⟨ref_35_23, by decide +kernel, by decide +kernel, margin_35_23⟩

private def ref_35_24 : List ℕ := List.replicate 11 34
private theorem margin_35_24 : 0 < concreteMedium 35 24 ref_35_24 := by decide +kernel
theorem cert_35_24 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 24 r :=
  ⟨ref_35_24, by decide +kernel, by decide +kernel, margin_35_24⟩

end KiwiLean.AuditC3
