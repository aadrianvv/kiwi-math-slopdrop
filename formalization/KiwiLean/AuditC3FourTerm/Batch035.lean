import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_25_16 : List ℕ := List.replicate 9 24
private theorem margin_25_16 : 0 < concreteMedium 25 16 ref_25_16 := by decide +kernel
theorem cert_25_16 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 16 r :=
  ⟨ref_25_16, by decide +kernel, by decide +kernel, margin_25_16⟩

private def ref_25_17 : List ℕ := List.replicate 8 24
private theorem margin_25_17 : 0 < concreteMedium 25 17 ref_25_17 := by decide +kernel
theorem cert_25_17 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 17 r :=
  ⟨ref_25_17, by decide +kernel, by decide +kernel, margin_25_17⟩

private def ref_25_18 : List ℕ := List.replicate 7 24
private theorem margin_25_18 : 0 < concreteMedium 25 18 ref_25_18 := by decide +kernel
theorem cert_25_18 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 18 r :=
  ⟨ref_25_18, by decide +kernel, by decide +kernel, margin_25_18⟩

private def ref_25_19 : List ℕ := List.replicate 6 24
private theorem margin_25_19 : 0 < concreteMedium 25 19 ref_25_19 := by decide +kernel
theorem cert_25_19 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 19 r :=
  ⟨ref_25_19, by decide +kernel, by decide +kernel, margin_25_19⟩

private def ref_25_20 : List ℕ := List.replicate 5 24
private theorem margin_25_20 : 0 < concreteMedium 25 20 ref_25_20 := by decide +kernel
theorem cert_25_20 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 20 r :=
  ⟨ref_25_20, by decide +kernel, by decide +kernel, margin_25_20⟩

private def ref_25_21 : List ℕ := List.replicate 4 24
private theorem margin_25_21 : 0 < concreteMedium 25 21 ref_25_21 := by decide +kernel
theorem cert_25_21 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 21 r :=
  ⟨ref_25_21, by decide +kernel, by decide +kernel, margin_25_21⟩

private def ref_25_22 : List ℕ := List.replicate 3 24
private theorem margin_25_22 : 0 < concreteMedium 25 22 ref_25_22 := by decide +kernel
theorem cert_25_22 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 22 r :=
  ⟨ref_25_22, by decide +kernel, by decide +kernel, margin_25_22⟩

private def ref_25_23 : List ℕ := List.replicate 2 24
private theorem margin_25_23 : 0 < concreteMedium 25 23 ref_25_23 := by decide +kernel
theorem cert_25_23 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 23 r :=
  ⟨ref_25_23, by decide +kernel, by decide +kernel, margin_25_23⟩

end KiwiLean.AuditC3
