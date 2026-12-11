import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_21_18 : List ℕ := List.replicate 3 20
private theorem margin_21_18 : 0 < concreteMedium 21 18 ref_21_18 := by decide +kernel
theorem cert_21_18 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 18 r :=
  ⟨ref_21_18, by decide +kernel, by decide +kernel, margin_21_18⟩

private def ref_21_19 : List ℕ := List.replicate 2 20
private theorem margin_21_19 : 0 < concreteMedium 21 19 ref_21_19 := by decide +kernel
theorem cert_21_19 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 19 r :=
  ⟨ref_21_19, by decide +kernel, by decide +kernel, margin_21_19⟩

private def ref_21_20 : List ℕ := List.replicate 1 20
private theorem margin_21_20 : 0 < concreteMedium 21 20 ref_21_20 := by decide +kernel
theorem cert_21_20 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 20 r :=
  ⟨ref_21_20, by decide +kernel, by decide +kernel, margin_21_20⟩

private def ref_22_0 : List ℕ := List.replicate 22 4
private theorem margin_22_0 : 0 < concreteMedium 22 0 ref_22_0 := by decide +kernel
theorem cert_22_0 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 0 r :=
  ⟨ref_22_0, by decide +kernel, by decide +kernel, margin_22_0⟩

private def ref_22_1 : List ℕ := List.replicate 16 4 ++ List.replicate 5 21
private theorem margin_22_1 : 0 < concreteMedium 22 1 ref_22_1 := by decide +kernel
theorem cert_22_1 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 1 r :=
  ⟨ref_22_1, by decide +kernel, by decide +kernel, margin_22_1⟩

private def ref_22_2 : List ℕ := List.replicate 12 5 ++ List.replicate 8 21
private theorem margin_22_2 : 0 < concreteMedium 22 2 ref_22_2 := by decide +kernel
theorem cert_22_2 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 2 r :=
  ⟨ref_22_2, by decide +kernel, by decide +kernel, margin_22_2⟩

private def ref_22_3 : List ℕ := List.replicate 8 9 ++ List.replicate 11 21
private theorem margin_22_3 : 0 < concreteMedium 22 3 ref_22_3 := by decide +kernel
theorem cert_22_3 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 3 r :=
  ⟨ref_22_3, by decide +kernel, by decide +kernel, margin_22_3⟩

private def ref_22_4 : List ℕ := List.replicate 18 21
private theorem margin_22_4 : 0 < concreteMedium 22 4 ref_22_4 := by decide +kernel
theorem cert_22_4 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 4 r :=
  ⟨ref_22_4, by decide +kernel, by decide +kernel, margin_22_4⟩

end KiwiLean.AuditC3
