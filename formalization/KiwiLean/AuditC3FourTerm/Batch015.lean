import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_18_3 : List ℕ := List.replicate 7 9 ++ List.replicate 8 17
private theorem margin_18_3 : 0 < concreteMedium 18 3 ref_18_3 := by decide +kernel
theorem cert_18_3 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 3 r :=
  ⟨ref_18_3, by decide +kernel, by decide +kernel, margin_18_3⟩

private def ref_18_4 : List ℕ := List.replicate 14 17
private theorem margin_18_4 : 0 < concreteMedium 18 4 ref_18_4 := by decide +kernel
theorem cert_18_4 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 4 r :=
  ⟨ref_18_4, by decide +kernel, by decide +kernel, margin_18_4⟩

private def ref_18_5 : List ℕ := List.replicate 13 17
private theorem margin_18_5 : 0 < concreteMedium 18 5 ref_18_5 := by decide +kernel
theorem cert_18_5 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 5 r :=
  ⟨ref_18_5, by decide +kernel, by decide +kernel, margin_18_5⟩

private def ref_18_6 : List ℕ := List.replicate 12 17
private theorem margin_18_6 : 0 < concreteMedium 18 6 ref_18_6 := by decide +kernel
theorem cert_18_6 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 6 r :=
  ⟨ref_18_6, by decide +kernel, by decide +kernel, margin_18_6⟩

private def ref_18_7 : List ℕ := List.replicate 11 17
private theorem margin_18_7 : 0 < concreteMedium 18 7 ref_18_7 := by decide +kernel
theorem cert_18_7 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 7 r :=
  ⟨ref_18_7, by decide +kernel, by decide +kernel, margin_18_7⟩

private def ref_18_8 : List ℕ := List.replicate 10 17
private theorem margin_18_8 : 0 < concreteMedium 18 8 ref_18_8 := by decide +kernel
theorem cert_18_8 : ∃ r : List ℕ, r.length = 10 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 8 r :=
  ⟨ref_18_8, by decide +kernel, by decide +kernel, margin_18_8⟩

private def ref_18_9 : List ℕ := List.replicate 9 17
private theorem margin_18_9 : 0 < concreteMedium 18 9 ref_18_9 := by decide +kernel
theorem cert_18_9 : ∃ r : List ℕ, r.length = 9 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 9 r :=
  ⟨ref_18_9, by decide +kernel, by decide +kernel, margin_18_9⟩

private def ref_18_10 : List ℕ := List.replicate 8 17
private theorem margin_18_10 : 0 < concreteMedium 18 10 ref_18_10 := by decide +kernel
theorem cert_18_10 : ∃ r : List ℕ, r.length = 8 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 18 10 r :=
  ⟨ref_18_10, by decide +kernel, by decide +kernel, margin_18_10⟩

end KiwiLean.AuditC3
