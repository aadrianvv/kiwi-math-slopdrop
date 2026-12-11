import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_10_7 : List ℕ := List.replicate 3 39
private theorem margin_10_7 : 0 < concreteMedium 10 7 ref_10_7 := by decide +kernel
theorem cert_10_7 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 10 7 r :=
  ⟨ref_10_7, by decide +kernel, by decide +kernel, margin_10_7⟩

private def ref_10_8 : List ℕ := List.replicate 2 39
private theorem margin_10_8 : 0 < concreteMedium 10 8 ref_10_8 := by decide +kernel
theorem cert_10_8 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 10 8 r :=
  ⟨ref_10_8, by decide +kernel, by decide +kernel, margin_10_8⟩

private def ref_10_9 : List ℕ := List.replicate 1 39
private theorem margin_10_9 : 0 < concreteMedium 10 9 ref_10_9 := by decide +kernel
theorem cert_10_9 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 10 9 r :=
  ⟨ref_10_9, by decide +kernel, by decide +kernel, margin_10_9⟩

private def ref_11_0 : List ℕ := List.replicate 11 4
private theorem margin_11_0 : 0 < concreteMedium 11 0 ref_11_0 := by decide +kernel
theorem cert_11_0 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 11 0 r :=
  ⟨ref_11_0, by decide +kernel, by decide +kernel, margin_11_0⟩

private def ref_11_1 : List ℕ := List.replicate 10 4
private theorem margin_11_1 : 0 < concreteMedium 11 1 ref_11_1 := by decide +kernel
theorem cert_11_1 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 11 1 r :=
  ⟨ref_11_1, by decide +kernel, by decide +kernel, margin_11_1⟩

private def ref_11_2 : List ℕ := List.replicate 3 4 ++ List.replicate 6 5
private theorem margin_11_2 : 0 < concreteMedium 11 2 ref_11_2 := by decide +kernel
theorem cert_11_2 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 11 2 r :=
  ⟨ref_11_2, by decide +kernel, by decide +kernel, margin_11_2⟩

private def ref_11_3 : List ℕ := List.replicate 4 9 ++ List.replicate 4 10
private theorem margin_11_3 : 0 < concreteMedium 11 3 ref_11_3 := by decide +kernel
theorem cert_11_3 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 11 3 r :=
  ⟨ref_11_3, by decide +kernel, by decide +kernel, margin_11_3⟩

private def ref_11_4 : List ℕ := List.replicate 7 10
private theorem margin_11_4 : 0 < concreteMedium 11 4 ref_11_4 := by decide +kernel
theorem cert_11_4 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 11 4 r :=
  ⟨ref_11_4, by decide +kernel, by decide +kernel, margin_11_4⟩

end KiwiLean.AuditC3
