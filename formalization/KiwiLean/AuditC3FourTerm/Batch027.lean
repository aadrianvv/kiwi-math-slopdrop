import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_22_21 : List ℕ := List.replicate 1 21
private theorem margin_22_21 : 0 < concreteMedium 22 21 ref_22_21 := by decide +kernel
theorem cert_22_21 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 22 21 r :=
  ⟨ref_22_21, by decide +kernel, by decide +kernel, margin_22_21⟩

private def ref_23_0 : List ℕ := List.replicate 23 4
private theorem margin_23_0 : 0 < concreteMedium 23 0 ref_23_0 := by decide +kernel
theorem cert_23_0 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 0 r :=
  ⟨ref_23_0, by decide +kernel, by decide +kernel, margin_23_0⟩

private def ref_23_1 : List ℕ := List.replicate 15 4 ++ List.replicate 1 5 ++ List.replicate 6 22
private theorem margin_23_1 : 0 < concreteMedium 23 1 ref_23_1 := by decide +kernel
theorem cert_23_1 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 1 r :=
  ⟨ref_23_1, by decide +kernel, by decide +kernel, margin_23_1⟩

private def ref_23_2 : List ℕ := List.replicate 12 5 ++ List.replicate 9 22
private theorem margin_23_2 : 0 < concreteMedium 23 2 ref_23_2 := by decide +kernel
theorem cert_23_2 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 2 r :=
  ⟨ref_23_2, by decide +kernel, by decide +kernel, margin_23_2⟩

private def ref_23_3 : List ℕ := List.replicate 9 9 ++ List.replicate 11 22
private theorem margin_23_3 : 0 < concreteMedium 23 3 ref_23_3 := by decide +kernel
theorem cert_23_3 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 3 r :=
  ⟨ref_23_3, by decide +kernel, by decide +kernel, margin_23_3⟩

private def ref_23_4 : List ℕ := List.replicate 19 22
private theorem margin_23_4 : 0 < concreteMedium 23 4 ref_23_4 := by decide +kernel
theorem cert_23_4 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 4 r :=
  ⟨ref_23_4, by decide +kernel, by decide +kernel, margin_23_4⟩

private def ref_23_5 : List ℕ := List.replicate 18 22
private theorem margin_23_5 : 0 < concreteMedium 23 5 ref_23_5 := by decide +kernel
theorem cert_23_5 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 5 r :=
  ⟨ref_23_5, by decide +kernel, by decide +kernel, margin_23_5⟩

private def ref_23_6 : List ℕ := List.replicate 17 22
private theorem margin_23_6 : 0 < concreteMedium 23 6 ref_23_6 := by decide +kernel
theorem cert_23_6 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 23 6 r :=
  ⟨ref_23_6, by decide +kernel, by decide +kernel, margin_23_6⟩

end KiwiLean.AuditC3
