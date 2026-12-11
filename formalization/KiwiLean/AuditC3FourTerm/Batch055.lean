import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_31_11 : List ℕ := List.replicate 20 30
private theorem margin_31_11 : 0 < concreteMedium 31 11 ref_31_11 := by decide +kernel
theorem cert_31_11 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 11 r :=
  ⟨ref_31_11, by decide +kernel, by decide +kernel, margin_31_11⟩

private def ref_31_12 : List ℕ := List.replicate 19 30
private theorem margin_31_12 : 0 < concreteMedium 31 12 ref_31_12 := by decide +kernel
theorem cert_31_12 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 12 r :=
  ⟨ref_31_12, by decide +kernel, by decide +kernel, margin_31_12⟩

private def ref_31_13 : List ℕ := List.replicate 18 30
private theorem margin_31_13 : 0 < concreteMedium 31 13 ref_31_13 := by decide +kernel
theorem cert_31_13 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 13 r :=
  ⟨ref_31_13, by decide +kernel, by decide +kernel, margin_31_13⟩

private def ref_31_14 : List ℕ := List.replicate 17 30
private theorem margin_31_14 : 0 < concreteMedium 31 14 ref_31_14 := by decide +kernel
theorem cert_31_14 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 14 r :=
  ⟨ref_31_14, by decide +kernel, by decide +kernel, margin_31_14⟩

private def ref_31_15 : List ℕ := List.replicate 16 30
private theorem margin_31_15 : 0 < concreteMedium 31 15 ref_31_15 := by decide +kernel
theorem cert_31_15 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 15 r :=
  ⟨ref_31_15, by decide +kernel, by decide +kernel, margin_31_15⟩

private def ref_31_16 : List ℕ := List.replicate 15 30
private theorem margin_31_16 : 0 < concreteMedium 31 16 ref_31_16 := by decide +kernel
theorem cert_31_16 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 16 r :=
  ⟨ref_31_16, by decide +kernel, by decide +kernel, margin_31_16⟩

private def ref_31_17 : List ℕ := List.replicate 14 30
private theorem margin_31_17 : 0 < concreteMedium 31 17 ref_31_17 := by decide +kernel
theorem cert_31_17 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 17 r :=
  ⟨ref_31_17, by decide +kernel, by decide +kernel, margin_31_17⟩

private def ref_31_18 : List ℕ := List.replicate 13 30
private theorem margin_31_18 : 0 < concreteMedium 31 18 ref_31_18 := by decide +kernel
theorem cert_31_18 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 18 r :=
  ⟨ref_31_18, by decide +kernel, by decide +kernel, margin_31_18⟩

end KiwiLean.AuditC3
