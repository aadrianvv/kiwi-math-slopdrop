import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_35_1 : List ℕ := List.replicate 13 4 ++ List.replicate 5 5 ++ List.replicate 16 34
private theorem margin_35_1 : 0 < concreteMedium 35 1 ref_35_1 := by decide +kernel
theorem cert_35_1 : ∃ r : List ℕ, r.length = 34 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 1 r :=
  ⟨ref_35_1, by decide +kernel, by decide +kernel, margin_35_1⟩

private def ref_35_2 : List ℕ := List.replicate 11 5 ++ List.replicate 3 9 ++ List.replicate 19 34
private theorem margin_35_2 : 0 < concreteMedium 35 2 ref_35_2 := by decide +kernel
theorem cert_35_2 : ∃ r : List ℕ, r.length = 33 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 2 r :=
  ⟨ref_35_2, by decide +kernel, by decide +kernel, margin_35_2⟩

private def ref_35_3 : List ℕ := List.replicate 12 9 ++ List.replicate 1 16 ++ List.replicate 19 34
private theorem margin_35_3 : 0 < concreteMedium 35 3 ref_35_3 := by decide +kernel
theorem cert_35_3 : ∃ r : List ℕ, r.length = 32 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 3 r :=
  ⟨ref_35_3, by decide +kernel, by decide +kernel, margin_35_3⟩

private def ref_35_4 : List ℕ := List.replicate 31 34
private theorem margin_35_4 : 0 < concreteMedium 35 4 ref_35_4 := by decide +kernel
theorem cert_35_4 : ∃ r : List ℕ, r.length = 31 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 4 r :=
  ⟨ref_35_4, by decide +kernel, by decide +kernel, margin_35_4⟩

private def ref_35_5 : List ℕ := List.replicate 30 34
private theorem margin_35_5 : 0 < concreteMedium 35 5 ref_35_5 := by decide +kernel
theorem cert_35_5 : ∃ r : List ℕ, r.length = 30 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 5 r :=
  ⟨ref_35_5, by decide +kernel, by decide +kernel, margin_35_5⟩

private def ref_35_6 : List ℕ := List.replicate 29 34
private theorem margin_35_6 : 0 < concreteMedium 35 6 ref_35_6 := by decide +kernel
theorem cert_35_6 : ∃ r : List ℕ, r.length = 29 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 6 r :=
  ⟨ref_35_6, by decide +kernel, by decide +kernel, margin_35_6⟩

private def ref_35_7 : List ℕ := List.replicate 28 34
private theorem margin_35_7 : 0 < concreteMedium 35 7 ref_35_7 := by decide +kernel
theorem cert_35_7 : ∃ r : List ℕ, r.length = 28 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 7 r :=
  ⟨ref_35_7, by decide +kernel, by decide +kernel, margin_35_7⟩

private def ref_35_8 : List ℕ := List.replicate 27 34
private theorem margin_35_8 : 0 < concreteMedium 35 8 ref_35_8 := by decide +kernel
theorem cert_35_8 : ∃ r : List ℕ, r.length = 27 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 8 r :=
  ⟨ref_35_8, by decide +kernel, by decide +kernel, margin_35_8⟩

end KiwiLean.AuditC3
