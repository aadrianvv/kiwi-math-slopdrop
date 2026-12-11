import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_35_9 : List ℕ := List.replicate 26 34
private theorem margin_35_9 : 0 < concreteMedium 35 9 ref_35_9 := by decide +kernel
theorem cert_35_9 : ∃ r : List ℕ, r.length = 26 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 9 r :=
  ⟨ref_35_9, by decide +kernel, by decide +kernel, margin_35_9⟩

private def ref_35_10 : List ℕ := List.replicate 25 34
private theorem margin_35_10 : 0 < concreteMedium 35 10 ref_35_10 := by decide +kernel
theorem cert_35_10 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 10 r :=
  ⟨ref_35_10, by decide +kernel, by decide +kernel, margin_35_10⟩

private def ref_35_11 : List ℕ := List.replicate 24 34
private theorem margin_35_11 : 0 < concreteMedium 35 11 ref_35_11 := by decide +kernel
theorem cert_35_11 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 11 r :=
  ⟨ref_35_11, by decide +kernel, by decide +kernel, margin_35_11⟩

private def ref_35_12 : List ℕ := List.replicate 23 34
private theorem margin_35_12 : 0 < concreteMedium 35 12 ref_35_12 := by decide +kernel
theorem cert_35_12 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 12 r :=
  ⟨ref_35_12, by decide +kernel, by decide +kernel, margin_35_12⟩

private def ref_35_13 : List ℕ := List.replicate 22 34
private theorem margin_35_13 : 0 < concreteMedium 35 13 ref_35_13 := by decide +kernel
theorem cert_35_13 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 13 r :=
  ⟨ref_35_13, by decide +kernel, by decide +kernel, margin_35_13⟩

private def ref_35_14 : List ℕ := List.replicate 21 34
private theorem margin_35_14 : 0 < concreteMedium 35 14 ref_35_14 := by decide +kernel
theorem cert_35_14 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 14 r :=
  ⟨ref_35_14, by decide +kernel, by decide +kernel, margin_35_14⟩

private def ref_35_15 : List ℕ := List.replicate 20 34
private theorem margin_35_15 : 0 < concreteMedium 35 15 ref_35_15 := by decide +kernel
theorem cert_35_15 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 15 r :=
  ⟨ref_35_15, by decide +kernel, by decide +kernel, margin_35_15⟩

private def ref_35_16 : List ℕ := List.replicate 19 34
private theorem margin_35_16 : 0 < concreteMedium 35 16 ref_35_16 := by decide +kernel
theorem cert_35_16 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 16 r :=
  ⟨ref_35_16, by decide +kernel, by decide +kernel, margin_35_16⟩

end KiwiLean.AuditC3
