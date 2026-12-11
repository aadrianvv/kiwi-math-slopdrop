import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_17_12 : List ℕ := List.replicate 5 16
private theorem margin_17_12 : 0 < concreteMedium 17 12 ref_17_12 := by decide +kernel
theorem cert_17_12 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 12 r :=
  ⟨ref_17_12, by decide +kernel, by decide +kernel, margin_17_12⟩

private def ref_17_13 : List ℕ := List.replicate 4 16
private theorem margin_17_13 : 0 < concreteMedium 17 13 ref_17_13 := by decide +kernel
theorem cert_17_13 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 13 r :=
  ⟨ref_17_13, by decide +kernel, by decide +kernel, margin_17_13⟩

private def ref_17_14 : List ℕ := List.replicate 3 16
private theorem margin_17_14 : 0 < concreteMedium 17 14 ref_17_14 := by decide +kernel
theorem cert_17_14 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 14 r :=
  ⟨ref_17_14, by decide +kernel, by decide +kernel, margin_17_14⟩

private def ref_17_15 : List ℕ := List.replicate 2 16
private theorem margin_17_15 : 0 < concreteMedium 17 15 ref_17_15 := by decide +kernel
theorem cert_17_15 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 15 r :=
  ⟨ref_17_15, by decide +kernel, by decide +kernel, margin_17_15⟩

private def ref_17_16 : List ℕ := List.replicate 1 16
private theorem margin_17_16 : 0 < concreteMedium 17 16 ref_17_16 := by decide +kernel
theorem cert_17_16 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 17 16 r :=
  ⟨ref_17_16, by decide +kernel, by decide +kernel, margin_17_16⟩

private def ref_18_0 : List ℕ := List.replicate 18 4
private theorem margin_18_0 : 0 < concreteMedium 18 0 ref_18_0 := by decide +kernel
theorem cert_18_0 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 0 r :=
  ⟨ref_18_0, by decide +kernel, by decide +kernel, margin_18_0⟩

private def ref_18_1 : List ℕ := List.replicate 16 4 ++ List.replicate 1 17
private theorem margin_18_1 : 0 < concreteMedium 18 1 ref_18_1 := by decide +kernel
theorem cert_18_1 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 1 r :=
  ⟨ref_18_1, by decide +kernel, by decide +kernel, margin_18_1⟩

private def ref_18_2 : List ℕ := List.replicate 12 5 ++ List.replicate 4 17
private theorem margin_18_2 : 0 < concreteMedium 18 2 ref_18_2 := by decide +kernel
theorem cert_18_2 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 2 r :=
  ⟨ref_18_2, by decide +kernel, by decide +kernel, margin_18_2⟩

end KiwiLean.AuditC3
