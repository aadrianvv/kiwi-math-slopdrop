import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_18_11 : List ℕ := List.replicate 7 17
private theorem margin_18_11 : 0 < concreteMedium 18 11 ref_18_11 := by decide +kernel
theorem cert_18_11 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 11 r :=
  ⟨ref_18_11, by decide +kernel, by decide +kernel, margin_18_11⟩

private def ref_18_12 : List ℕ := List.replicate 6 17
private theorem margin_18_12 : 0 < concreteMedium 18 12 ref_18_12 := by decide +kernel
theorem cert_18_12 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 12 r :=
  ⟨ref_18_12, by decide +kernel, by decide +kernel, margin_18_12⟩

private def ref_18_13 : List ℕ := List.replicate 5 17
private theorem margin_18_13 : 0 < concreteMedium 18 13 ref_18_13 := by decide +kernel
theorem cert_18_13 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 13 r :=
  ⟨ref_18_13, by decide +kernel, by decide +kernel, margin_18_13⟩

private def ref_18_14 : List ℕ := List.replicate 4 17
private theorem margin_18_14 : 0 < concreteMedium 18 14 ref_18_14 := by decide +kernel
theorem cert_18_14 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 14 r :=
  ⟨ref_18_14, by decide +kernel, by decide +kernel, margin_18_14⟩

private def ref_18_15 : List ℕ := List.replicate 3 17
private theorem margin_18_15 : 0 < concreteMedium 18 15 ref_18_15 := by decide +kernel
theorem cert_18_15 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 15 r :=
  ⟨ref_18_15, by decide +kernel, by decide +kernel, margin_18_15⟩

private def ref_18_16 : List ℕ := List.replicate 2 17
private theorem margin_18_16 : 0 < concreteMedium 18 16 ref_18_16 := by decide +kernel
theorem cert_18_16 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 16 r :=
  ⟨ref_18_16, by decide +kernel, by decide +kernel, margin_18_16⟩

private def ref_18_17 : List ℕ := List.replicate 1 17
private theorem margin_18_17 : 0 < concreteMedium 18 17 ref_18_17 := by decide +kernel
theorem cert_18_17 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 17 r :=
  ⟨ref_18_17, by decide +kernel, by decide +kernel, margin_18_17⟩

private def ref_19_0 : List ℕ := List.replicate 19 4
private theorem margin_19_0 : 0 < concreteMedium 19 0 ref_19_0 := by decide +kernel
theorem cert_19_0 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 0 r :=
  ⟨ref_19_0, by decide +kernel, by decide +kernel, margin_19_0⟩

end KiwiLean.AuditC3
