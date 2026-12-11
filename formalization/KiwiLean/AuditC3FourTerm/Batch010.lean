import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_15_11 : List ℕ := List.replicate 4 14
private theorem margin_15_11 : 0 < concreteMedium 15 11 ref_15_11 := by decide +kernel
theorem cert_15_11 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 11 r :=
  ⟨ref_15_11, by decide +kernel, by decide +kernel, margin_15_11⟩

private def ref_15_12 : List ℕ := List.replicate 3 14
private theorem margin_15_12 : 0 < concreteMedium 15 12 ref_15_12 := by decide +kernel
theorem cert_15_12 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 12 r :=
  ⟨ref_15_12, by decide +kernel, by decide +kernel, margin_15_12⟩

private def ref_15_13 : List ℕ := List.replicate 2 14
private theorem margin_15_13 : 0 < concreteMedium 15 13 ref_15_13 := by decide +kernel
theorem cert_15_13 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 13 r :=
  ⟨ref_15_13, by decide +kernel, by decide +kernel, margin_15_13⟩

private def ref_15_14 : List ℕ := List.replicate 1 14
private theorem margin_15_14 : 0 < concreteMedium 15 14 ref_15_14 := by decide +kernel
theorem cert_15_14 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 14 r :=
  ⟨ref_15_14, by decide +kernel, by decide +kernel, margin_15_14⟩

private def ref_16_0 : List ℕ := List.replicate 16 4
private theorem margin_16_0 : 0 < concreteMedium 16 0 ref_16_0 := by decide +kernel
theorem cert_16_0 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 0 r :=
  ⟨ref_16_0, by decide +kernel, by decide +kernel, margin_16_0⟩

private def ref_16_1 : List ℕ := List.replicate 15 4
private theorem margin_16_1 : 0 < concreteMedium 16 1 ref_16_1 := by decide +kernel
theorem cert_16_1 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 1 r :=
  ⟨ref_16_1, by decide +kernel, by decide +kernel, margin_16_1⟩

private def ref_16_2 : List ℕ := List.replicate 12 5 ++ List.replicate 2 15
private theorem margin_16_2 : 0 < concreteMedium 16 2 ref_16_2 := by decide +kernel
theorem cert_16_2 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 2 r :=
  ⟨ref_16_2, by decide +kernel, by decide +kernel, margin_16_2⟩

private def ref_16_3 : List ℕ := List.replicate 6 9 ++ List.replicate 7 15
private theorem margin_16_3 : 0 < concreteMedium 16 3 ref_16_3 := by decide +kernel
theorem cert_16_3 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 3 r :=
  ⟨ref_16_3, by decide +kernel, by decide +kernel, margin_16_3⟩

end KiwiLean.AuditC3
