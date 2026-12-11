import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_9_8 : List ℕ := List.replicate 1 28
private theorem margin_9_8 : 0 < concreteMedium 9 8 ref_9_8 := by decide +kernel
theorem cert_9_8 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 9 8 r :=
  ⟨ref_9_8, by decide +kernel, by decide +kernel, margin_9_8⟩

private def ref_10_0 : List ℕ := List.replicate 10 4
private theorem margin_10_0 : 0 < concreteMedium 10 0 ref_10_0 := by decide +kernel
theorem cert_10_0 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 10 0 r :=
  ⟨ref_10_0, by decide +kernel, by decide +kernel, margin_10_0⟩

private def ref_10_1 : List ℕ := List.replicate 9 4
private theorem margin_10_1 : 0 < concreteMedium 10 1 ref_10_1 := by decide +kernel
theorem cert_10_1 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 10 1 r :=
  ⟨ref_10_1, by decide +kernel, by decide +kernel, margin_10_1⟩

private def ref_10_2 : List ℕ := List.replicate 4 4 ++ List.replicate 4 5
private theorem margin_10_2 : 0 < concreteMedium 10 2 ref_10_2 := by decide +kernel
theorem cert_10_2 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 10 2 r :=
  ⟨ref_10_2, by decide +kernel, by decide +kernel, margin_10_2⟩

private def ref_10_3 : List ℕ := List.replicate 7 9
private theorem margin_10_3 : 0 < concreteMedium 10 3 ref_10_3 := by decide +kernel
theorem cert_10_3 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 10 3 r :=
  ⟨ref_10_3, by decide +kernel, by decide +kernel, margin_10_3⟩

private def ref_10_4 : List ℕ := List.replicate 6 38
private theorem margin_10_4 : 0 < concreteMedium 10 4 ref_10_4 := by decide +kernel
theorem cert_10_4 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 10 4 r :=
  ⟨ref_10_4, by decide +kernel, by decide +kernel, margin_10_4⟩

private def ref_10_5 : List ℕ := List.replicate 5 39
private theorem margin_10_5 : 0 < concreteMedium 10 5 ref_10_5 := by decide +kernel
theorem cert_10_5 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 10 5 r :=
  ⟨ref_10_5, by decide +kernel, by decide +kernel, margin_10_5⟩

private def ref_10_6 : List ℕ := List.replicate 4 39
private theorem margin_10_6 : 0 < concreteMedium 10 6 ref_10_6 := by decide +kernel
theorem cert_10_6 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 10 6 r :=
  ⟨ref_10_6, by decide +kernel, by decide +kernel, margin_10_6⟩

end KiwiLean.AuditC3
