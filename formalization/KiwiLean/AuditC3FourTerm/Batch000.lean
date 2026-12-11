import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_9_0 : List ℕ := List.replicate 9 4
private theorem margin_9_0 : 0 < concreteMedium 9 0 ref_9_0 := by decide +kernel
theorem cert_9_0 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 9 0 r :=
  ⟨ref_9_0, by decide +kernel, by decide +kernel, margin_9_0⟩

private def ref_9_1 : List ℕ := List.replicate 8 4
private theorem margin_9_1 : 0 < concreteMedium 9 1 ref_9_1 := by decide +kernel
theorem cert_9_1 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 9 1 r :=
  ⟨ref_9_1, by decide +kernel, by decide +kernel, margin_9_1⟩

private def ref_9_2 : List ℕ := List.replicate 6 4 ++ List.replicate 1 5
private theorem margin_9_2 : 0 < concreteMedium 9 2 ref_9_2 := by decide +kernel
theorem cert_9_2 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 9 2 r :=
  ⟨ref_9_2, by decide +kernel, by decide +kernel, margin_9_2⟩

private def ref_9_3 : List ℕ := List.replicate 6 9
private theorem margin_9_3 : 0 < concreteMedium 9 3 ref_9_3 := by decide +kernel
theorem cert_9_3 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 9 3 r :=
  ⟨ref_9_3, by decide +kernel, by decide +kernel, margin_9_3⟩

private def ref_9_4 : List ℕ := List.replicate 5 26
private theorem margin_9_4 : 0 < concreteMedium 9 4 ref_9_4 := by decide +kernel
theorem cert_9_4 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 9 4 r :=
  ⟨ref_9_4, by decide +kernel, by decide +kernel, margin_9_4⟩

private def ref_9_5 : List ℕ := List.replicate 4 27
private theorem margin_9_5 : 0 < concreteMedium 9 5 ref_9_5 := by decide +kernel
theorem cert_9_5 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 9 5 r :=
  ⟨ref_9_5, by decide +kernel, by decide +kernel, margin_9_5⟩

private def ref_9_6 : List ℕ := List.replicate 3 28
private theorem margin_9_6 : 0 < concreteMedium 9 6 ref_9_6 := by decide +kernel
theorem cert_9_6 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 9 6 r :=
  ⟨ref_9_6, by decide +kernel, by decide +kernel, margin_9_6⟩

private def ref_9_7 : List ℕ := List.replicate 2 28
private theorem margin_9_7 : 0 < concreteMedium 9 7 ref_9_7 := by decide +kernel
theorem cert_9_7 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 9 7 r :=
  ⟨ref_9_7, by decide +kernel, by decide +kernel, margin_9_7⟩

end KiwiLean.AuditC3
