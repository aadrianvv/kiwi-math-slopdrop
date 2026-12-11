import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_30_9 : List ℕ := List.replicate 21 29
private theorem margin_30_9 : 0 < concreteMedium 30 9 ref_30_9 := by decide +kernel
theorem cert_30_9 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 9 r :=
  ⟨ref_30_9, by decide +kernel, by decide +kernel, margin_30_9⟩

private def ref_30_10 : List ℕ := List.replicate 20 29
private theorem margin_30_10 : 0 < concreteMedium 30 10 ref_30_10 := by decide +kernel
theorem cert_30_10 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 10 r :=
  ⟨ref_30_10, by decide +kernel, by decide +kernel, margin_30_10⟩

private def ref_30_11 : List ℕ := List.replicate 19 29
private theorem margin_30_11 : 0 < concreteMedium 30 11 ref_30_11 := by decide +kernel
theorem cert_30_11 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 11 r :=
  ⟨ref_30_11, by decide +kernel, by decide +kernel, margin_30_11⟩

private def ref_30_12 : List ℕ := List.replicate 18 29
private theorem margin_30_12 : 0 < concreteMedium 30 12 ref_30_12 := by decide +kernel
theorem cert_30_12 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 12 r :=
  ⟨ref_30_12, by decide +kernel, by decide +kernel, margin_30_12⟩

private def ref_30_13 : List ℕ := List.replicate 17 29
private theorem margin_30_13 : 0 < concreteMedium 30 13 ref_30_13 := by decide +kernel
theorem cert_30_13 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 13 r :=
  ⟨ref_30_13, by decide +kernel, by decide +kernel, margin_30_13⟩

private def ref_30_14 : List ℕ := List.replicate 16 29
private theorem margin_30_14 : 0 < concreteMedium 30 14 ref_30_14 := by decide +kernel
theorem cert_30_14 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 14 r :=
  ⟨ref_30_14, by decide +kernel, by decide +kernel, margin_30_14⟩

private def ref_30_15 : List ℕ := List.replicate 15 29
private theorem margin_30_15 : 0 < concreteMedium 30 15 ref_30_15 := by decide +kernel
theorem cert_30_15 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 15 r :=
  ⟨ref_30_15, by decide +kernel, by decide +kernel, margin_30_15⟩

private def ref_30_16 : List ℕ := List.replicate 14 29
private theorem margin_30_16 : 0 < concreteMedium 30 16 ref_30_16 := by decide +kernel
theorem cert_30_16 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 16 r :=
  ⟨ref_30_16, by decide +kernel, by decide +kernel, margin_30_16⟩

end KiwiLean.AuditC3
