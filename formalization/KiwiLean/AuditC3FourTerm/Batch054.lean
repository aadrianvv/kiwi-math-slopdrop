import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_31_3 : List ℕ := List.replicate 11 9 ++ List.replicate 17 30
private theorem margin_31_3 : 0 < concreteMedium 31 3 ref_31_3 := by decide +kernel
theorem cert_31_3 : ∃ r : List ℕ, r.length = 28 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 3 r :=
  ⟨ref_31_3, by decide +kernel, by decide +kernel, margin_31_3⟩

private def ref_31_4 : List ℕ := List.replicate 27 30
private theorem margin_31_4 : 0 < concreteMedium 31 4 ref_31_4 := by decide +kernel
theorem cert_31_4 : ∃ r : List ℕ, r.length = 27 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 4 r :=
  ⟨ref_31_4, by decide +kernel, by decide +kernel, margin_31_4⟩

private def ref_31_5 : List ℕ := List.replicate 26 30
private theorem margin_31_5 : 0 < concreteMedium 31 5 ref_31_5 := by decide +kernel
theorem cert_31_5 : ∃ r : List ℕ, r.length = 26 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 5 r :=
  ⟨ref_31_5, by decide +kernel, by decide +kernel, margin_31_5⟩

private def ref_31_6 : List ℕ := List.replicate 25 30
private theorem margin_31_6 : 0 < concreteMedium 31 6 ref_31_6 := by decide +kernel
theorem cert_31_6 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 6 r :=
  ⟨ref_31_6, by decide +kernel, by decide +kernel, margin_31_6⟩

private def ref_31_7 : List ℕ := List.replicate 24 30
private theorem margin_31_7 : 0 < concreteMedium 31 7 ref_31_7 := by decide +kernel
theorem cert_31_7 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 7 r :=
  ⟨ref_31_7, by decide +kernel, by decide +kernel, margin_31_7⟩

private def ref_31_8 : List ℕ := List.replicate 23 30
private theorem margin_31_8 : 0 < concreteMedium 31 8 ref_31_8 := by decide +kernel
theorem cert_31_8 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 8 r :=
  ⟨ref_31_8, by decide +kernel, by decide +kernel, margin_31_8⟩

private def ref_31_9 : List ℕ := List.replicate 22 30
private theorem margin_31_9 : 0 < concreteMedium 31 9 ref_31_9 := by decide +kernel
theorem cert_31_9 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 9 r :=
  ⟨ref_31_9, by decide +kernel, by decide +kernel, margin_31_9⟩

private def ref_31_10 : List ℕ := List.replicate 21 30
private theorem margin_31_10 : 0 < concreteMedium 31 10 ref_31_10 := by decide +kernel
theorem cert_31_10 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 31 10 r :=
  ⟨ref_31_10, by decide +kernel, by decide +kernel, margin_31_10⟩

end KiwiLean.AuditC3
