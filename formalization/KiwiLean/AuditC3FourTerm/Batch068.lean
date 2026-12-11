import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_34_19 : List ℕ := List.replicate 15 33
private theorem margin_34_19 : 0 < concreteMedium 34 19 ref_34_19 := by decide +kernel
theorem cert_34_19 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 19 r :=
  ⟨ref_34_19, by decide +kernel, by decide +kernel, margin_34_19⟩

private def ref_34_20 : List ℕ := List.replicate 14 33
private theorem margin_34_20 : 0 < concreteMedium 34 20 ref_34_20 := by decide +kernel
theorem cert_34_20 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 20 r :=
  ⟨ref_34_20, by decide +kernel, by decide +kernel, margin_34_20⟩

private def ref_34_21 : List ℕ := List.replicate 13 33
private theorem margin_34_21 : 0 < concreteMedium 34 21 ref_34_21 := by decide +kernel
theorem cert_34_21 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 21 r :=
  ⟨ref_34_21, by decide +kernel, by decide +kernel, margin_34_21⟩

private def ref_34_22 : List ℕ := List.replicate 12 33
private theorem margin_34_22 : 0 < concreteMedium 34 22 ref_34_22 := by decide +kernel
theorem cert_34_22 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 22 r :=
  ⟨ref_34_22, by decide +kernel, by decide +kernel, margin_34_22⟩

private def ref_34_23 : List ℕ := List.replicate 11 33
private theorem margin_34_23 : 0 < concreteMedium 34 23 ref_34_23 := by decide +kernel
theorem cert_34_23 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 23 r :=
  ⟨ref_34_23, by decide +kernel, by decide +kernel, margin_34_23⟩

private def ref_34_24 : List ℕ := List.replicate 10 33
private theorem margin_34_24 : 0 < concreteMedium 34 24 ref_34_24 := by decide +kernel
theorem cert_34_24 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 24 r :=
  ⟨ref_34_24, by decide +kernel, by decide +kernel, margin_34_24⟩

private def ref_34_25 : List ℕ := List.replicate 9 33
private theorem margin_34_25 : 0 < concreteMedium 34 25 ref_34_25 := by decide +kernel
theorem cert_34_25 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 25 r :=
  ⟨ref_34_25, by decide +kernel, by decide +kernel, margin_34_25⟩

private def ref_34_26 : List ℕ := List.replicate 8 33
private theorem margin_34_26 : 0 < concreteMedium 34 26 ref_34_26 := by decide +kernel
theorem cert_34_26 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 26 r :=
  ⟨ref_34_26, by decide +kernel, by decide +kernel, margin_34_26⟩

end KiwiLean.AuditC3
