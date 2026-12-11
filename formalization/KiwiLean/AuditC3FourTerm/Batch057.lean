import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_31_27 : List ℕ := List.replicate 4 30
private theorem margin_31_27 : 0 < concreteMedium 31 27 ref_31_27 := by decide +kernel
theorem cert_31_27 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 27 r :=
  ⟨ref_31_27, by decide +kernel, by decide +kernel, margin_31_27⟩

private def ref_31_28 : List ℕ := List.replicate 3 30
private theorem margin_31_28 : 0 < concreteMedium 31 28 ref_31_28 := by decide +kernel
theorem cert_31_28 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 28 r :=
  ⟨ref_31_28, by decide +kernel, by decide +kernel, margin_31_28⟩

private def ref_31_29 : List ℕ := List.replicate 2 30
private theorem margin_31_29 : 0 < concreteMedium 31 29 ref_31_29 := by decide +kernel
theorem cert_31_29 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 29 r :=
  ⟨ref_31_29, by decide +kernel, by decide +kernel, margin_31_29⟩

private def ref_31_30 : List ℕ := List.replicate 1 30
private theorem margin_31_30 : 0 < concreteMedium 31 30 ref_31_30 := by decide +kernel
theorem cert_31_30 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 30 r :=
  ⟨ref_31_30, by decide +kernel, by decide +kernel, margin_31_30⟩

private def ref_32_0 : List ℕ := List.replicate 27 4 ++ List.replicate 5 31
private theorem margin_32_0 : 0 < concreteMedium 32 0 ref_32_0 := by decide +kernel
theorem cert_32_0 : ∃ r : List ℕ, r.length = 32 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 0 r :=
  ⟨ref_32_0, by decide +kernel, by decide +kernel, margin_32_0⟩

private def ref_32_1 : List ℕ := List.replicate 14 4 ++ List.replicate 4 5 ++ List.replicate 13 31
private theorem margin_32_1 : 0 < concreteMedium 32 1 ref_32_1 := by decide +kernel
theorem cert_32_1 : ∃ r : List ℕ, r.length = 31 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 1 r :=
  ⟨ref_32_1, by decide +kernel, by decide +kernel, margin_32_1⟩

private def ref_32_2 : List ℕ := List.replicate 1 4 ++ List.replicate 11 5 ++ List.replicate 2 9 ++ List.replicate 16 31
private theorem margin_32_2 : 0 < concreteMedium 32 2 ref_32_2 := by decide +kernel
theorem cert_32_2 : ∃ r : List ℕ, r.length = 30 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 2 r :=
  ⟨ref_32_2, by decide +kernel, by decide +kernel, margin_32_2⟩

private def ref_32_3 : List ℕ := List.replicate 11 9 ++ List.replicate 1 30 ++ List.replicate 17 31
private theorem margin_32_3 : 0 < concreteMedium 32 3 ref_32_3 := by decide +kernel
theorem cert_32_3 : ∃ r : List ℕ, r.length = 29 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 3 r :=
  ⟨ref_32_3, by decide +kernel, by decide +kernel, margin_32_3⟩

end KiwiLean.AuditC3
