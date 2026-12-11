import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_15_3 : List ℕ := List.replicate 6 9 ++ List.replicate 6 14
private theorem margin_15_3 : 0 < concreteMedium 15 3 ref_15_3 := by decide +kernel
theorem cert_15_3 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 3 r :=
  ⟨ref_15_3, by decide +kernel, by decide +kernel, margin_15_3⟩

private def ref_15_4 : List ℕ := List.replicate 11 14
private theorem margin_15_4 : 0 < concreteMedium 15 4 ref_15_4 := by decide +kernel
theorem cert_15_4 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 4 r :=
  ⟨ref_15_4, by decide +kernel, by decide +kernel, margin_15_4⟩

private def ref_15_5 : List ℕ := List.replicate 10 14
private theorem margin_15_5 : 0 < concreteMedium 15 5 ref_15_5 := by decide +kernel
theorem cert_15_5 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 5 r :=
  ⟨ref_15_5, by decide +kernel, by decide +kernel, margin_15_5⟩

private def ref_15_6 : List ℕ := List.replicate 9 14
private theorem margin_15_6 : 0 < concreteMedium 15 6 ref_15_6 := by decide +kernel
theorem cert_15_6 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 6 r :=
  ⟨ref_15_6, by decide +kernel, by decide +kernel, margin_15_6⟩

private def ref_15_7 : List ℕ := List.replicate 8 14
private theorem margin_15_7 : 0 < concreteMedium 15 7 ref_15_7 := by decide +kernel
theorem cert_15_7 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 7 r :=
  ⟨ref_15_7, by decide +kernel, by decide +kernel, margin_15_7⟩

private def ref_15_8 : List ℕ := List.replicate 7 14
private theorem margin_15_8 : 0 < concreteMedium 15 8 ref_15_8 := by decide +kernel
theorem cert_15_8 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 8 r :=
  ⟨ref_15_8, by decide +kernel, by decide +kernel, margin_15_8⟩

private def ref_15_9 : List ℕ := List.replicate 6 14
private theorem margin_15_9 : 0 < concreteMedium 15 9 ref_15_9 := by decide +kernel
theorem cert_15_9 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 9 r :=
  ⟨ref_15_9, by decide +kernel, by decide +kernel, margin_15_9⟩

private def ref_15_10 : List ℕ := List.replicate 5 14
private theorem margin_15_10 : 0 < concreteMedium 15 10 ref_15_10 := by decide +kernel
theorem cert_15_10 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 15 10 r :=
  ⟨ref_15_10, by decide +kernel, by decide +kernel, margin_15_10⟩

end KiwiLean.AuditC3
