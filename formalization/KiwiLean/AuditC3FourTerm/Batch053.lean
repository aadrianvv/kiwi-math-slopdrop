import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_30_25 : List ℕ := List.replicate 5 29
private theorem margin_30_25 : 0 < concreteMedium 30 25 ref_30_25 := by decide +kernel
theorem cert_30_25 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 25 r :=
  ⟨ref_30_25, by decide +kernel, by decide +kernel, margin_30_25⟩

private def ref_30_26 : List ℕ := List.replicate 4 29
private theorem margin_30_26 : 0 < concreteMedium 30 26 ref_30_26 := by decide +kernel
theorem cert_30_26 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 26 r :=
  ⟨ref_30_26, by decide +kernel, by decide +kernel, margin_30_26⟩

private def ref_30_27 : List ℕ := List.replicate 3 29
private theorem margin_30_27 : 0 < concreteMedium 30 27 ref_30_27 := by decide +kernel
theorem cert_30_27 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 27 r :=
  ⟨ref_30_27, by decide +kernel, by decide +kernel, margin_30_27⟩

private def ref_30_28 : List ℕ := List.replicate 2 29
private theorem margin_30_28 : 0 < concreteMedium 30 28 ref_30_28 := by decide +kernel
theorem cert_30_28 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 28 r :=
  ⟨ref_30_28, by decide +kernel, by decide +kernel, margin_30_28⟩

private def ref_30_29 : List ℕ := List.replicate 1 29
private theorem margin_30_29 : 0 < concreteMedium 30 29 ref_30_29 := by decide +kernel
theorem cert_30_29 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 29 r :=
  ⟨ref_30_29, by decide +kernel, by decide +kernel, margin_30_29⟩

private def ref_31_0 : List ℕ := List.replicate 27 4 ++ List.replicate 4 30
private theorem margin_31_0 : 0 < concreteMedium 31 0 ref_31_0 := by decide +kernel
theorem cert_31_0 : ∃ r : List ℕ, r.length = 31 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 0 r :=
  ⟨ref_31_0, by decide +kernel, by decide +kernel, margin_31_0⟩

private def ref_31_1 : List ℕ := List.replicate 14 4 ++ List.replicate 4 5 ++ List.replicate 12 30
private theorem margin_31_1 : 0 < concreteMedium 31 1 ref_31_1 := by decide +kernel
theorem cert_31_1 : ∃ r : List ℕ, r.length = 30 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 1 r :=
  ⟨ref_31_1, by decide +kernel, by decide +kernel, margin_31_1⟩

private def ref_31_2 : List ℕ := List.replicate 12 5 ++ List.replicate 2 9 ++ List.replicate 15 30
private theorem margin_31_2 : 0 < concreteMedium 31 2 ref_31_2 := by decide +kernel
theorem cert_31_2 : ∃ r : List ℕ, r.length = 29 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 2 r :=
  ⟨ref_31_2, by decide +kernel, by decide +kernel, margin_31_2⟩

end KiwiLean.AuditC3
