import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_30_17 : List ℕ := List.replicate 13 29
private theorem margin_30_17 : 0 < concreteMedium 30 17 ref_30_17 := by decide +kernel
theorem cert_30_17 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 17 r :=
  ⟨ref_30_17, by decide +kernel, by decide +kernel, margin_30_17⟩

private def ref_30_18 : List ℕ := List.replicate 12 29
private theorem margin_30_18 : 0 < concreteMedium 30 18 ref_30_18 := by decide +kernel
theorem cert_30_18 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 18 r :=
  ⟨ref_30_18, by decide +kernel, by decide +kernel, margin_30_18⟩

private def ref_30_19 : List ℕ := List.replicate 11 29
private theorem margin_30_19 : 0 < concreteMedium 30 19 ref_30_19 := by decide +kernel
theorem cert_30_19 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 19 r :=
  ⟨ref_30_19, by decide +kernel, by decide +kernel, margin_30_19⟩

private def ref_30_20 : List ℕ := List.replicate 10 29
private theorem margin_30_20 : 0 < concreteMedium 30 20 ref_30_20 := by decide +kernel
theorem cert_30_20 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 20 r :=
  ⟨ref_30_20, by decide +kernel, by decide +kernel, margin_30_20⟩

private def ref_30_21 : List ℕ := List.replicate 9 29
private theorem margin_30_21 : 0 < concreteMedium 30 21 ref_30_21 := by decide +kernel
theorem cert_30_21 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 21 r :=
  ⟨ref_30_21, by decide +kernel, by decide +kernel, margin_30_21⟩

private def ref_30_22 : List ℕ := List.replicate 8 29
private theorem margin_30_22 : 0 < concreteMedium 30 22 ref_30_22 := by decide +kernel
theorem cert_30_22 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 22 r :=
  ⟨ref_30_22, by decide +kernel, by decide +kernel, margin_30_22⟩

private def ref_30_23 : List ℕ := List.replicate 7 29
private theorem margin_30_23 : 0 < concreteMedium 30 23 ref_30_23 := by decide +kernel
theorem cert_30_23 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 23 r :=
  ⟨ref_30_23, by decide +kernel, by decide +kernel, margin_30_23⟩

private def ref_30_24 : List ℕ := List.replicate 6 29
private theorem margin_30_24 : 0 < concreteMedium 30 24 ref_30_24 := by decide +kernel
theorem cert_30_24 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 24 r :=
  ⟨ref_30_24, by decide +kernel, by decide +kernel, margin_30_24⟩

end KiwiLean.AuditC3
