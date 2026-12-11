import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_38_21 : List ℕ := List.replicate 17 37
private theorem margin_38_21 : 0 < concreteMedium 38 21 ref_38_21 := by decide +kernel
theorem cert_38_21 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 21 r :=
  ⟨ref_38_21, by decide +kernel, by decide +kernel, margin_38_21⟩

private def ref_38_22 : List ℕ := List.replicate 16 37
private theorem margin_38_22 : 0 < concreteMedium 38 22 ref_38_22 := by decide +kernel
theorem cert_38_22 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 22 r :=
  ⟨ref_38_22, by decide +kernel, by decide +kernel, margin_38_22⟩

private def ref_38_23 : List ℕ := List.replicate 15 37
private theorem margin_38_23 : 0 < concreteMedium 38 23 ref_38_23 := by decide +kernel
theorem cert_38_23 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 23 r :=
  ⟨ref_38_23, by decide +kernel, by decide +kernel, margin_38_23⟩

private def ref_38_24 : List ℕ := List.replicate 14 37
private theorem margin_38_24 : 0 < concreteMedium 38 24 ref_38_24 := by decide +kernel
theorem cert_38_24 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 24 r :=
  ⟨ref_38_24, by decide +kernel, by decide +kernel, margin_38_24⟩

private def ref_38_25 : List ℕ := List.replicate 13 37
private theorem margin_38_25 : 0 < concreteMedium 38 25 ref_38_25 := by decide +kernel
theorem cert_38_25 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 25 r :=
  ⟨ref_38_25, by decide +kernel, by decide +kernel, margin_38_25⟩

private def ref_38_26 : List ℕ := List.replicate 12 37
private theorem margin_38_26 : 0 < concreteMedium 38 26 ref_38_26 := by decide +kernel
theorem cert_38_26 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 26 r :=
  ⟨ref_38_26, by decide +kernel, by decide +kernel, margin_38_26⟩

private def ref_38_27 : List ℕ := List.replicate 11 37
private theorem margin_38_27 : 0 < concreteMedium 38 27 ref_38_27 := by decide +kernel
theorem cert_38_27 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 27 r :=
  ⟨ref_38_27, by decide +kernel, by decide +kernel, margin_38_27⟩

private def ref_38_28 : List ℕ := List.replicate 10 37
private theorem margin_38_28 : 0 < concreteMedium 38 28 ref_38_28 := by decide +kernel
theorem cert_38_28 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 28 r :=
  ⟨ref_38_28, by decide +kernel, by decide +kernel, margin_38_28⟩

end KiwiLean.AuditC3
