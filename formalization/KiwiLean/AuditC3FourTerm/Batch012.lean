import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_16_12 : List ℕ := List.replicate 4 15
private theorem margin_16_12 : 0 < concreteMedium 16 12 ref_16_12 := by decide +kernel
theorem cert_16_12 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 12 r :=
  ⟨ref_16_12, by decide +kernel, by decide +kernel, margin_16_12⟩

private def ref_16_13 : List ℕ := List.replicate 3 15
private theorem margin_16_13 : 0 < concreteMedium 16 13 ref_16_13 := by decide +kernel
theorem cert_16_13 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 13 r :=
  ⟨ref_16_13, by decide +kernel, by decide +kernel, margin_16_13⟩

private def ref_16_14 : List ℕ := List.replicate 2 15
private theorem margin_16_14 : 0 < concreteMedium 16 14 ref_16_14 := by decide +kernel
theorem cert_16_14 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 14 r :=
  ⟨ref_16_14, by decide +kernel, by decide +kernel, margin_16_14⟩

private def ref_16_15 : List ℕ := List.replicate 1 15
private theorem margin_16_15 : 0 < concreteMedium 16 15 ref_16_15 := by decide +kernel
theorem cert_16_15 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 16 15 r :=
  ⟨ref_16_15, by decide +kernel, by decide +kernel, margin_16_15⟩

private def ref_17_0 : List ℕ := List.replicate 17 4
private theorem margin_17_0 : 0 < concreteMedium 17 0 ref_17_0 := by decide +kernel
theorem cert_17_0 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 0 r :=
  ⟨ref_17_0, by decide +kernel, by decide +kernel, margin_17_0⟩

private def ref_17_1 : List ℕ := List.replicate 16 4
private theorem margin_17_1 : 0 < concreteMedium 17 1 ref_17_1 := by decide +kernel
theorem cert_17_1 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 1 r :=
  ⟨ref_17_1, by decide +kernel, by decide +kernel, margin_17_1⟩

private def ref_17_2 : List ℕ := List.replicate 12 5 ++ List.replicate 3 16
private theorem margin_17_2 : 0 < concreteMedium 17 2 ref_17_2 := by decide +kernel
theorem cert_17_2 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 2 r :=
  ⟨ref_17_2, by decide +kernel, by decide +kernel, margin_17_2⟩

private def ref_17_3 : List ℕ := List.replicate 6 9 ++ List.replicate 8 16
private theorem margin_17_3 : 0 < concreteMedium 17 3 ref_17_3 := by decide +kernel
theorem cert_17_3 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 3 r :=
  ⟨ref_17_3, by decide +kernel, by decide +kernel, margin_17_3⟩

end KiwiLean.AuditC3
