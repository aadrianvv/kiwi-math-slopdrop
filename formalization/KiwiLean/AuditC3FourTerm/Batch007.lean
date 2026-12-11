import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_14_1 : List ℕ := List.replicate 13 4
private theorem margin_14_1 : 0 < concreteMedium 14 1 ref_14_1 := by decide +kernel
theorem cert_14_1 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 14 1 r :=
  ⟨ref_14_1, by decide +kernel, by decide +kernel, margin_14_1⟩

private def ref_14_2 : List ℕ := List.replicate 12 5
private theorem margin_14_2 : 0 < concreteMedium 14 2 ref_14_2 := by decide +kernel
theorem cert_14_2 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 14 2 r :=
  ⟨ref_14_2, by decide +kernel, by decide +kernel, margin_14_2⟩

private def ref_14_3 : List ℕ := List.replicate 5 9 ++ List.replicate 6 13
private theorem margin_14_3 : 0 < concreteMedium 14 3 ref_14_3 := by decide +kernel
theorem cert_14_3 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 14 3 r :=
  ⟨ref_14_3, by decide +kernel, by decide +kernel, margin_14_3⟩

private def ref_14_4 : List ℕ := List.replicate 10 13
private theorem margin_14_4 : 0 < concreteMedium 14 4 ref_14_4 := by decide +kernel
theorem cert_14_4 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 14 4 r :=
  ⟨ref_14_4, by decide +kernel, by decide +kernel, margin_14_4⟩

private def ref_14_5 : List ℕ := List.replicate 9 13
private theorem margin_14_5 : 0 < concreteMedium 14 5 ref_14_5 := by decide +kernel
theorem cert_14_5 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 14 5 r :=
  ⟨ref_14_5, by decide +kernel, by decide +kernel, margin_14_5⟩

private def ref_14_6 : List ℕ := List.replicate 8 13
private theorem margin_14_6 : 0 < concreteMedium 14 6 ref_14_6 := by decide +kernel
theorem cert_14_6 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 14 6 r :=
  ⟨ref_14_6, by decide +kernel, by decide +kernel, margin_14_6⟩

private def ref_14_7 : List ℕ := List.replicate 7 13
private theorem margin_14_7 : 0 < concreteMedium 14 7 ref_14_7 := by decide +kernel
theorem cert_14_7 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 14 7 r :=
  ⟨ref_14_7, by decide +kernel, by decide +kernel, margin_14_7⟩

private def ref_14_8 : List ℕ := List.replicate 6 13
private theorem margin_14_8 : 0 < concreteMedium 14 8 ref_14_8 := by decide +kernel
theorem cert_14_8 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 14 8 r :=
  ⟨ref_14_8, by decide +kernel, by decide +kernel, margin_14_8⟩

end KiwiLean.AuditC3
