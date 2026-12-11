import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_30_1 : List ℕ := List.replicate 13 4 ++ List.replicate 4 5 ++ List.replicate 12 29
private theorem margin_30_1 : 0 < concreteMedium 30 1 ref_30_1 := by decide +kernel
theorem cert_30_1 : ∃ r : List ℕ, r.length = 29 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 1 r :=
  ⟨ref_30_1, by decide +kernel, by decide +kernel, margin_30_1⟩

private def ref_30_2 : List ℕ := List.replicate 12 5 ++ List.replicate 2 9 ++ List.replicate 14 29
private theorem margin_30_2 : 0 < concreteMedium 30 2 ref_30_2 := by decide +kernel
theorem cert_30_2 : ∃ r : List ℕ, r.length = 28 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 2 r :=
  ⟨ref_30_2, by decide +kernel, by decide +kernel, margin_30_2⟩

private def ref_30_3 : List ℕ := List.replicate 11 9 ++ List.replicate 16 29
private theorem margin_30_3 : 0 < concreteMedium 30 3 ref_30_3 := by decide +kernel
theorem cert_30_3 : ∃ r : List ℕ, r.length = 27 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 3 r :=
  ⟨ref_30_3, by decide +kernel, by decide +kernel, margin_30_3⟩

private def ref_30_4 : List ℕ := List.replicate 26 29
private theorem margin_30_4 : 0 < concreteMedium 30 4 ref_30_4 := by decide +kernel
theorem cert_30_4 : ∃ r : List ℕ, r.length = 26 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 4 r :=
  ⟨ref_30_4, by decide +kernel, by decide +kernel, margin_30_4⟩

private def ref_30_5 : List ℕ := List.replicate 25 29
private theorem margin_30_5 : 0 < concreteMedium 30 5 ref_30_5 := by decide +kernel
theorem cert_30_5 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 5 r :=
  ⟨ref_30_5, by decide +kernel, by decide +kernel, margin_30_5⟩

private def ref_30_6 : List ℕ := List.replicate 24 29
private theorem margin_30_6 : 0 < concreteMedium 30 6 ref_30_6 := by decide +kernel
theorem cert_30_6 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 6 r :=
  ⟨ref_30_6, by decide +kernel, by decide +kernel, margin_30_6⟩

private def ref_30_7 : List ℕ := List.replicate 23 29
private theorem margin_30_7 : 0 < concreteMedium 30 7 ref_30_7 := by decide +kernel
theorem cert_30_7 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 7 r :=
  ⟨ref_30_7, by decide +kernel, by decide +kernel, margin_30_7⟩

private def ref_30_8 : List ℕ := List.replicate 22 29
private theorem margin_30_8 : 0 < concreteMedium 30 8 ref_30_8 := by decide +kernel
theorem cert_30_8 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 30 8 r :=
  ⟨ref_30_8, by decide +kernel, by decide +kernel, margin_30_8⟩

end KiwiLean.AuditC3
