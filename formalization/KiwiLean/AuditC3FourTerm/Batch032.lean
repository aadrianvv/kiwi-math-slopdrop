import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_24_16 : List ℕ := List.replicate 8 23
private theorem margin_24_16 : 0 < concreteMedium 24 16 ref_24_16 := by decide +kernel
theorem cert_24_16 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 16 r :=
  ⟨ref_24_16, by decide +kernel, by decide +kernel, margin_24_16⟩

private def ref_24_17 : List ℕ := List.replicate 7 23
private theorem margin_24_17 : 0 < concreteMedium 24 17 ref_24_17 := by decide +kernel
theorem cert_24_17 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 17 r :=
  ⟨ref_24_17, by decide +kernel, by decide +kernel, margin_24_17⟩

private def ref_24_18 : List ℕ := List.replicate 6 23
private theorem margin_24_18 : 0 < concreteMedium 24 18 ref_24_18 := by decide +kernel
theorem cert_24_18 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 18 r :=
  ⟨ref_24_18, by decide +kernel, by decide +kernel, margin_24_18⟩

private def ref_24_19 : List ℕ := List.replicate 5 23
private theorem margin_24_19 : 0 < concreteMedium 24 19 ref_24_19 := by decide +kernel
theorem cert_24_19 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 19 r :=
  ⟨ref_24_19, by decide +kernel, by decide +kernel, margin_24_19⟩

private def ref_24_20 : List ℕ := List.replicate 4 23
private theorem margin_24_20 : 0 < concreteMedium 24 20 ref_24_20 := by decide +kernel
theorem cert_24_20 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 20 r :=
  ⟨ref_24_20, by decide +kernel, by decide +kernel, margin_24_20⟩

private def ref_24_21 : List ℕ := List.replicate 3 23
private theorem margin_24_21 : 0 < concreteMedium 24 21 ref_24_21 := by decide +kernel
theorem cert_24_21 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 21 r :=
  ⟨ref_24_21, by decide +kernel, by decide +kernel, margin_24_21⟩

private def ref_24_22 : List ℕ := List.replicate 2 23
private theorem margin_24_22 : 0 < concreteMedium 24 22 ref_24_22 := by decide +kernel
theorem cert_24_22 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 22 r :=
  ⟨ref_24_22, by decide +kernel, by decide +kernel, margin_24_22⟩

private def ref_24_23 : List ℕ := List.replicate 1 23
private theorem margin_24_23 : 0 < concreteMedium 24 23 ref_24_23 := by decide +kernel
theorem cert_24_23 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 23 r :=
  ⟨ref_24_23, by decide +kernel, by decide +kernel, margin_24_23⟩

end KiwiLean.AuditC3
