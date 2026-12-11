import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_35_25 : List ℕ := List.replicate 10 34
private theorem margin_35_25 : 0 < concreteMedium 35 25 ref_35_25 := by decide +kernel
theorem cert_35_25 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 25 r :=
  ⟨ref_35_25, by decide +kernel, by decide +kernel, margin_35_25⟩

private def ref_35_26 : List ℕ := List.replicate 9 34
private theorem margin_35_26 : 0 < concreteMedium 35 26 ref_35_26 := by decide +kernel
theorem cert_35_26 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 26 r :=
  ⟨ref_35_26, by decide +kernel, by decide +kernel, margin_35_26⟩

private def ref_35_27 : List ℕ := List.replicate 8 34
private theorem margin_35_27 : 0 < concreteMedium 35 27 ref_35_27 := by decide +kernel
theorem cert_35_27 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 27 r :=
  ⟨ref_35_27, by decide +kernel, by decide +kernel, margin_35_27⟩

private def ref_35_28 : List ℕ := List.replicate 7 34
private theorem margin_35_28 : 0 < concreteMedium 35 28 ref_35_28 := by decide +kernel
theorem cert_35_28 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 28 r :=
  ⟨ref_35_28, by decide +kernel, by decide +kernel, margin_35_28⟩

private def ref_35_29 : List ℕ := List.replicate 6 34
private theorem margin_35_29 : 0 < concreteMedium 35 29 ref_35_29 := by decide +kernel
theorem cert_35_29 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 29 r :=
  ⟨ref_35_29, by decide +kernel, by decide +kernel, margin_35_29⟩

private def ref_35_30 : List ℕ := List.replicate 5 34
private theorem margin_35_30 : 0 < concreteMedium 35 30 ref_35_30 := by decide +kernel
theorem cert_35_30 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 30 r :=
  ⟨ref_35_30, by decide +kernel, by decide +kernel, margin_35_30⟩

private def ref_35_31 : List ℕ := List.replicate 4 34
private theorem margin_35_31 : 0 < concreteMedium 35 31 ref_35_31 := by decide +kernel
theorem cert_35_31 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 31 r :=
  ⟨ref_35_31, by decide +kernel, by decide +kernel, margin_35_31⟩

private def ref_35_32 : List ℕ := List.replicate 3 34
private theorem margin_35_32 : 0 < concreteMedium 35 32 ref_35_32 := by decide +kernel
theorem cert_35_32 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 32 r :=
  ⟨ref_35_32, by decide +kernel, by decide +kernel, margin_35_32⟩

end KiwiLean.AuditC3
