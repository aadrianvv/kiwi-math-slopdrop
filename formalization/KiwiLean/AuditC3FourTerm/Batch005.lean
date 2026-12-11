import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_12_10 : List ℕ := List.replicate 2 11
private theorem margin_12_10 : 0 < concreteMedium 12 10 ref_12_10 := by decide +kernel
theorem cert_12_10 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 12 10 r :=
  ⟨ref_12_10, by decide +kernel, by decide +kernel, margin_12_10⟩

private def ref_12_11 : List ℕ := List.replicate 1 11
private theorem margin_12_11 : 0 < concreteMedium 12 11 ref_12_11 := by decide +kernel
theorem cert_12_11 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 12 11 r :=
  ⟨ref_12_11, by decide +kernel, by decide +kernel, margin_12_11⟩

private def ref_13_0 : List ℕ := List.replicate 13 4
private theorem margin_13_0 : 0 < concreteMedium 13 0 ref_13_0 := by decide +kernel
theorem cert_13_0 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 13 0 r :=
  ⟨ref_13_0, by decide +kernel, by decide +kernel, margin_13_0⟩

private def ref_13_1 : List ℕ := List.replicate 12 4
private theorem margin_13_1 : 0 < concreteMedium 13 1 ref_13_1 := by decide +kernel
theorem cert_13_1 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 13 1 r :=
  ⟨ref_13_1, by decide +kernel, by decide +kernel, margin_13_1⟩

private def ref_13_2 : List ℕ := List.replicate 11 5
private theorem margin_13_2 : 0 < concreteMedium 13 2 ref_13_2 := by decide +kernel
theorem cert_13_2 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 13 2 r :=
  ⟨ref_13_2, by decide +kernel, by decide +kernel, margin_13_2⟩

private def ref_13_3 : List ℕ := List.replicate 5 9 ++ List.replicate 5 12
private theorem margin_13_3 : 0 < concreteMedium 13 3 ref_13_3 := by decide +kernel
theorem cert_13_3 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 13 3 r :=
  ⟨ref_13_3, by decide +kernel, by decide +kernel, margin_13_3⟩

private def ref_13_4 : List ℕ := List.replicate 9 12
private theorem margin_13_4 : 0 < concreteMedium 13 4 ref_13_4 := by decide +kernel
theorem cert_13_4 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 13 4 r :=
  ⟨ref_13_4, by decide +kernel, by decide +kernel, margin_13_4⟩

private def ref_13_5 : List ℕ := List.replicate 8 12
private theorem margin_13_5 : 0 < concreteMedium 13 5 ref_13_5 := by decide +kernel
theorem cert_13_5 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 13 5 r :=
  ⟨ref_13_5, by decide +kernel, by decide +kernel, margin_13_5⟩

end KiwiLean.AuditC3
