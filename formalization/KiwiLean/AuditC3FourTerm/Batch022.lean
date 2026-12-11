import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_21_2 : List ℕ := List.replicate 12 5 ++ List.replicate 7 20
private theorem margin_21_2 : 0 < concreteMedium 21 2 ref_21_2 := by decide +kernel
theorem cert_21_2 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 2 r :=
  ⟨ref_21_2, by decide +kernel, by decide +kernel, margin_21_2⟩

private def ref_21_3 : List ℕ := List.replicate 8 9 ++ List.replicate 10 20
private theorem margin_21_3 : 0 < concreteMedium 21 3 ref_21_3 := by decide +kernel
theorem cert_21_3 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 3 r :=
  ⟨ref_21_3, by decide +kernel, by decide +kernel, margin_21_3⟩

private def ref_21_4 : List ℕ := List.replicate 17 20
private theorem margin_21_4 : 0 < concreteMedium 21 4 ref_21_4 := by decide +kernel
theorem cert_21_4 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 4 r :=
  ⟨ref_21_4, by decide +kernel, by decide +kernel, margin_21_4⟩

private def ref_21_5 : List ℕ := List.replicate 16 20
private theorem margin_21_5 : 0 < concreteMedium 21 5 ref_21_5 := by decide +kernel
theorem cert_21_5 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 5 r :=
  ⟨ref_21_5, by decide +kernel, by decide +kernel, margin_21_5⟩

private def ref_21_6 : List ℕ := List.replicate 15 20
private theorem margin_21_6 : 0 < concreteMedium 21 6 ref_21_6 := by decide +kernel
theorem cert_21_6 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 6 r :=
  ⟨ref_21_6, by decide +kernel, by decide +kernel, margin_21_6⟩

private def ref_21_7 : List ℕ := List.replicate 14 20
private theorem margin_21_7 : 0 < concreteMedium 21 7 ref_21_7 := by decide +kernel
theorem cert_21_7 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 7 r :=
  ⟨ref_21_7, by decide +kernel, by decide +kernel, margin_21_7⟩

private def ref_21_8 : List ℕ := List.replicate 13 20
private theorem margin_21_8 : 0 < concreteMedium 21 8 ref_21_8 := by decide +kernel
theorem cert_21_8 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 8 r :=
  ⟨ref_21_8, by decide +kernel, by decide +kernel, margin_21_8⟩

private def ref_21_9 : List ℕ := List.replicate 12 20
private theorem margin_21_9 : 0 < concreteMedium 21 9 ref_21_9 := by decide +kernel
theorem cert_21_9 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 21 9 r :=
  ⟨ref_21_9, by decide +kernel, by decide +kernel, margin_21_9⟩

end KiwiLean.AuditC3
