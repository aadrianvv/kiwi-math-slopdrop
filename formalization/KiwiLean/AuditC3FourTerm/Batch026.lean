import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_22_13 : List ℕ := List.replicate 9 21
private theorem margin_22_13 : 0 < concreteMedium 22 13 ref_22_13 := by decide +kernel
theorem cert_22_13 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 13 r :=
  ⟨ref_22_13, by decide +kernel, by decide +kernel, margin_22_13⟩

private def ref_22_14 : List ℕ := List.replicate 8 21
private theorem margin_22_14 : 0 < concreteMedium 22 14 ref_22_14 := by decide +kernel
theorem cert_22_14 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 14 r :=
  ⟨ref_22_14, by decide +kernel, by decide +kernel, margin_22_14⟩

private def ref_22_15 : List ℕ := List.replicate 7 21
private theorem margin_22_15 : 0 < concreteMedium 22 15 ref_22_15 := by decide +kernel
theorem cert_22_15 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 15 r :=
  ⟨ref_22_15, by decide +kernel, by decide +kernel, margin_22_15⟩

private def ref_22_16 : List ℕ := List.replicate 6 21
private theorem margin_22_16 : 0 < concreteMedium 22 16 ref_22_16 := by decide +kernel
theorem cert_22_16 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 16 r :=
  ⟨ref_22_16, by decide +kernel, by decide +kernel, margin_22_16⟩

private def ref_22_17 : List ℕ := List.replicate 5 21
private theorem margin_22_17 : 0 < concreteMedium 22 17 ref_22_17 := by decide +kernel
theorem cert_22_17 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 17 r :=
  ⟨ref_22_17, by decide +kernel, by decide +kernel, margin_22_17⟩

private def ref_22_18 : List ℕ := List.replicate 4 21
private theorem margin_22_18 : 0 < concreteMedium 22 18 ref_22_18 := by decide +kernel
theorem cert_22_18 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 18 r :=
  ⟨ref_22_18, by decide +kernel, by decide +kernel, margin_22_18⟩

private def ref_22_19 : List ℕ := List.replicate 3 21
private theorem margin_22_19 : 0 < concreteMedium 22 19 ref_22_19 := by decide +kernel
theorem cert_22_19 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 19 r :=
  ⟨ref_22_19, by decide +kernel, by decide +kernel, margin_22_19⟩

private def ref_22_20 : List ℕ := List.replicate 2 21
private theorem margin_22_20 : 0 < concreteMedium 22 20 ref_22_20 := by decide +kernel
theorem cert_22_20 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 20 r :=
  ⟨ref_22_20, by decide +kernel, by decide +kernel, margin_22_20⟩

end KiwiLean.AuditC3
