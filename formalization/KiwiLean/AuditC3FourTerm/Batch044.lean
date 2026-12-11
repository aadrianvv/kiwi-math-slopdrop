import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_28_10 : List ℕ := List.replicate 18 27
private theorem margin_28_10 : 0 < concreteMedium 28 10 ref_28_10 := by decide +kernel
theorem cert_28_10 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 10 r :=
  ⟨ref_28_10, by decide +kernel, by decide +kernel, margin_28_10⟩

private def ref_28_11 : List ℕ := List.replicate 17 27
private theorem margin_28_11 : 0 < concreteMedium 28 11 ref_28_11 := by decide +kernel
theorem cert_28_11 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 11 r :=
  ⟨ref_28_11, by decide +kernel, by decide +kernel, margin_28_11⟩

private def ref_28_12 : List ℕ := List.replicate 16 27
private theorem margin_28_12 : 0 < concreteMedium 28 12 ref_28_12 := by decide +kernel
theorem cert_28_12 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 12 r :=
  ⟨ref_28_12, by decide +kernel, by decide +kernel, margin_28_12⟩

private def ref_28_13 : List ℕ := List.replicate 15 27
private theorem margin_28_13 : 0 < concreteMedium 28 13 ref_28_13 := by decide +kernel
theorem cert_28_13 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 13 r :=
  ⟨ref_28_13, by decide +kernel, by decide +kernel, margin_28_13⟩

private def ref_28_14 : List ℕ := List.replicate 14 27
private theorem margin_28_14 : 0 < concreteMedium 28 14 ref_28_14 := by decide +kernel
theorem cert_28_14 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 14 r :=
  ⟨ref_28_14, by decide +kernel, by decide +kernel, margin_28_14⟩

private def ref_28_15 : List ℕ := List.replicate 13 27
private theorem margin_28_15 : 0 < concreteMedium 28 15 ref_28_15 := by decide +kernel
theorem cert_28_15 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 15 r :=
  ⟨ref_28_15, by decide +kernel, by decide +kernel, margin_28_15⟩

private def ref_28_16 : List ℕ := List.replicate 12 27
private theorem margin_28_16 : 0 < concreteMedium 28 16 ref_28_16 := by decide +kernel
theorem cert_28_16 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 16 r :=
  ⟨ref_28_16, by decide +kernel, by decide +kernel, margin_28_16⟩

private def ref_28_17 : List ℕ := List.replicate 11 27
private theorem margin_28_17 : 0 < concreteMedium 28 17 ref_28_17 := by decide +kernel
theorem cert_28_17 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 17 r :=
  ⟨ref_28_17, by decide +kernel, by decide +kernel, margin_28_17⟩

end KiwiLean.AuditC3
