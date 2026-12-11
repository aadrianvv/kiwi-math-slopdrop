import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_29_14 : List ℕ := List.replicate 15 28
private theorem margin_29_14 : 0 < concreteMedium 29 14 ref_29_14 := by decide +kernel
theorem cert_29_14 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 14 r :=
  ⟨ref_29_14, by decide +kernel, by decide +kernel, margin_29_14⟩

private def ref_29_15 : List ℕ := List.replicate 14 28
private theorem margin_29_15 : 0 < concreteMedium 29 15 ref_29_15 := by decide +kernel
theorem cert_29_15 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 15 r :=
  ⟨ref_29_15, by decide +kernel, by decide +kernel, margin_29_15⟩

private def ref_29_16 : List ℕ := List.replicate 13 28
private theorem margin_29_16 : 0 < concreteMedium 29 16 ref_29_16 := by decide +kernel
theorem cert_29_16 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 16 r :=
  ⟨ref_29_16, by decide +kernel, by decide +kernel, margin_29_16⟩

private def ref_29_17 : List ℕ := List.replicate 12 28
private theorem margin_29_17 : 0 < concreteMedium 29 17 ref_29_17 := by decide +kernel
theorem cert_29_17 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 17 r :=
  ⟨ref_29_17, by decide +kernel, by decide +kernel, margin_29_17⟩

private def ref_29_18 : List ℕ := List.replicate 11 28
private theorem margin_29_18 : 0 < concreteMedium 29 18 ref_29_18 := by decide +kernel
theorem cert_29_18 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 18 r :=
  ⟨ref_29_18, by decide +kernel, by decide +kernel, margin_29_18⟩

private def ref_29_19 : List ℕ := List.replicate 10 28
private theorem margin_29_19 : 0 < concreteMedium 29 19 ref_29_19 := by decide +kernel
theorem cert_29_19 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 19 r :=
  ⟨ref_29_19, by decide +kernel, by decide +kernel, margin_29_19⟩

private def ref_29_20 : List ℕ := List.replicate 9 28
private theorem margin_29_20 : 0 < concreteMedium 29 20 ref_29_20 := by decide +kernel
theorem cert_29_20 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 20 r :=
  ⟨ref_29_20, by decide +kernel, by decide +kernel, margin_29_20⟩

private def ref_29_21 : List ℕ := List.replicate 8 28
private theorem margin_29_21 : 0 < concreteMedium 29 21 ref_29_21 := by decide +kernel
theorem cert_29_21 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 29 21 r :=
  ⟨ref_29_21, by decide +kernel, by decide +kernel, margin_29_21⟩

end KiwiLean.AuditC3
