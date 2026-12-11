import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_32_28 : List ℕ := List.replicate 4 31
private theorem margin_32_28 : 0 < concreteMedium 32 28 ref_32_28 := by decide +kernel
theorem cert_32_28 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 28 r :=
  ⟨ref_32_28, by decide +kernel, by decide +kernel, margin_32_28⟩

private def ref_32_29 : List ℕ := List.replicate 3 31
private theorem margin_32_29 : 0 < concreteMedium 32 29 ref_32_29 := by decide +kernel
theorem cert_32_29 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 29 r :=
  ⟨ref_32_29, by decide +kernel, by decide +kernel, margin_32_29⟩

private def ref_32_30 : List ℕ := List.replicate 2 31
private theorem margin_32_30 : 0 < concreteMedium 32 30 ref_32_30 := by decide +kernel
theorem cert_32_30 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 30 r :=
  ⟨ref_32_30, by decide +kernel, by decide +kernel, margin_32_30⟩

private def ref_32_31 : List ℕ := List.replicate 1 31
private theorem margin_32_31 : 0 < concreteMedium 32 31 ref_32_31 := by decide +kernel
theorem cert_32_31 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 32 31 r :=
  ⟨ref_32_31, by decide +kernel, by decide +kernel, margin_32_31⟩

private def ref_33_0 : List ℕ := List.replicate 27 4 ++ List.replicate 6 32
private theorem margin_33_0 : 0 < concreteMedium 33 0 ref_33_0 := by decide +kernel
theorem cert_33_0 : ∃ r : List ℕ, r.length = 33 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 0 r :=
  ⟨ref_33_0, by decide +kernel, by decide +kernel, margin_33_0⟩

private def ref_33_1 : List ℕ := List.replicate 13 4 ++ List.replicate 5 5 ++ List.replicate 14 32
private theorem margin_33_1 : 0 < concreteMedium 33 1 ref_33_1 := by decide +kernel
theorem cert_33_1 : ∃ r : List ℕ, r.length = 32 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 1 r :=
  ⟨ref_33_1, by decide +kernel, by decide +kernel, margin_33_1⟩

private def ref_33_2 : List ℕ := List.replicate 1 4 ++ List.replicate 11 5 ++ List.replicate 2 9 ++ List.replicate 17 32
private theorem margin_33_2 : 0 < concreteMedium 33 2 ref_33_2 := by decide +kernel
theorem cert_33_2 : ∃ r : List ℕ, r.length = 31 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 2 r :=
  ⟨ref_33_2, by decide +kernel, by decide +kernel, margin_33_2⟩

private def ref_33_3 : List ℕ := List.replicate 12 9 ++ List.replicate 18 32
private theorem margin_33_3 : 0 < concreteMedium 33 3 ref_33_3 := by decide +kernel
theorem cert_33_3 : ∃ r : List ℕ, r.length = 30 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 3 r :=
  ⟨ref_33_3, by decide +kernel, by decide +kernel, margin_33_3⟩

end KiwiLean.AuditC3
