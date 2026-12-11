import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_37_2 : List ℕ := List.replicate 1 4 ++ List.replicate 11 5 ++ List.replicate 3 9 ++ List.replicate 20 36
private theorem margin_37_2 : 0 < concreteMedium 37 2 ref_37_2 := by decide +kernel
theorem cert_37_2 : ∃ r : List ℕ, r.length = 35 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 2 r :=
  ⟨ref_37_2, by decide +kernel, by decide +kernel, margin_37_2⟩

private def ref_37_3 : List ℕ := List.replicate 13 9 ++ List.replicate 1 20 ++ List.replicate 20 36
private theorem margin_37_3 : 0 < concreteMedium 37 3 ref_37_3 := by decide +kernel
theorem cert_37_3 : ∃ r : List ℕ, r.length = 34 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 3 r :=
  ⟨ref_37_3, by decide +kernel, by decide +kernel, margin_37_3⟩

private def ref_37_4 : List ℕ := List.replicate 33 36
private theorem margin_37_4 : 0 < concreteMedium 37 4 ref_37_4 := by decide +kernel
theorem cert_37_4 : ∃ r : List ℕ, r.length = 33 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 4 r :=
  ⟨ref_37_4, by decide +kernel, by decide +kernel, margin_37_4⟩

private def ref_37_5 : List ℕ := List.replicate 32 36
private theorem margin_37_5 : 0 < concreteMedium 37 5 ref_37_5 := by decide +kernel
theorem cert_37_5 : ∃ r : List ℕ, r.length = 32 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 5 r :=
  ⟨ref_37_5, by decide +kernel, by decide +kernel, margin_37_5⟩

private def ref_37_6 : List ℕ := List.replicate 31 36
private theorem margin_37_6 : 0 < concreteMedium 37 6 ref_37_6 := by decide +kernel
theorem cert_37_6 : ∃ r : List ℕ, r.length = 31 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 6 r :=
  ⟨ref_37_6, by decide +kernel, by decide +kernel, margin_37_6⟩

private def ref_37_7 : List ℕ := List.replicate 30 36
private theorem margin_37_7 : 0 < concreteMedium 37 7 ref_37_7 := by decide +kernel
theorem cert_37_7 : ∃ r : List ℕ, r.length = 30 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 7 r :=
  ⟨ref_37_7, by decide +kernel, by decide +kernel, margin_37_7⟩

private def ref_37_8 : List ℕ := List.replicate 29 36
private theorem margin_37_8 : 0 < concreteMedium 37 8 ref_37_8 := by decide +kernel
theorem cert_37_8 : ∃ r : List ℕ, r.length = 29 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 8 r :=
  ⟨ref_37_8, by decide +kernel, by decide +kernel, margin_37_8⟩

private def ref_37_9 : List ℕ := List.replicate 28 36
private theorem margin_37_9 : 0 < concreteMedium 37 9 ref_37_9 := by decide +kernel
theorem cert_37_9 : ∃ r : List ℕ, r.length = 28 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 9 r :=
  ⟨ref_37_9, by decide +kernel, by decide +kernel, margin_37_9⟩

end KiwiLean.AuditC3
