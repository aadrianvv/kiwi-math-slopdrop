import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_32_12 : List ℕ := List.replicate 20 31
private theorem margin_32_12 : 0 < concreteMedium 32 12 ref_32_12 := by decide +kernel
theorem cert_32_12 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 12 r :=
  ⟨ref_32_12, by decide +kernel, by decide +kernel, margin_32_12⟩

private def ref_32_13 : List ℕ := List.replicate 19 31
private theorem margin_32_13 : 0 < concreteMedium 32 13 ref_32_13 := by decide +kernel
theorem cert_32_13 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 13 r :=
  ⟨ref_32_13, by decide +kernel, by decide +kernel, margin_32_13⟩

private def ref_32_14 : List ℕ := List.replicate 18 31
private theorem margin_32_14 : 0 < concreteMedium 32 14 ref_32_14 := by decide +kernel
theorem cert_32_14 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 14 r :=
  ⟨ref_32_14, by decide +kernel, by decide +kernel, margin_32_14⟩

private def ref_32_15 : List ℕ := List.replicate 17 31
private theorem margin_32_15 : 0 < concreteMedium 32 15 ref_32_15 := by decide +kernel
theorem cert_32_15 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 15 r :=
  ⟨ref_32_15, by decide +kernel, by decide +kernel, margin_32_15⟩

private def ref_32_16 : List ℕ := List.replicate 16 31
private theorem margin_32_16 : 0 < concreteMedium 32 16 ref_32_16 := by decide +kernel
theorem cert_32_16 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 16 r :=
  ⟨ref_32_16, by decide +kernel, by decide +kernel, margin_32_16⟩

private def ref_32_17 : List ℕ := List.replicate 15 31
private theorem margin_32_17 : 0 < concreteMedium 32 17 ref_32_17 := by decide +kernel
theorem cert_32_17 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 17 r :=
  ⟨ref_32_17, by decide +kernel, by decide +kernel, margin_32_17⟩

private def ref_32_18 : List ℕ := List.replicate 14 31
private theorem margin_32_18 : 0 < concreteMedium 32 18 ref_32_18 := by decide +kernel
theorem cert_32_18 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 18 r :=
  ⟨ref_32_18, by decide +kernel, by decide +kernel, margin_32_18⟩

private def ref_32_19 : List ℕ := List.replicate 13 31
private theorem margin_32_19 : 0 < concreteMedium 32 19 ref_32_19 := by decide +kernel
theorem cert_32_19 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 19 r :=
  ⟨ref_32_19, by decide +kernel, by decide +kernel, margin_32_19⟩

end KiwiLean.AuditC3
