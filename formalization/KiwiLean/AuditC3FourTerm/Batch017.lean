import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_19_1 : List ℕ := List.replicate 16 4 ++ List.replicate 2 18
private theorem margin_19_1 : 0 < concreteMedium 19 1 ref_19_1 := by decide +kernel
theorem cert_19_1 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 1 r :=
  ⟨ref_19_1, by decide +kernel, by decide +kernel, margin_19_1⟩

private def ref_19_2 : List ℕ := List.replicate 12 5 ++ List.replicate 5 18
private theorem margin_19_2 : 0 < concreteMedium 19 2 ref_19_2 := by decide +kernel
theorem cert_19_2 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 2 r :=
  ⟨ref_19_2, by decide +kernel, by decide +kernel, margin_19_2⟩

private def ref_19_3 : List ℕ := List.replicate 7 9 ++ List.replicate 9 18
private theorem margin_19_3 : 0 < concreteMedium 19 3 ref_19_3 := by decide +kernel
theorem cert_19_3 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 3 r :=
  ⟨ref_19_3, by decide +kernel, by decide +kernel, margin_19_3⟩

private def ref_19_4 : List ℕ := List.replicate 15 18
private theorem margin_19_4 : 0 < concreteMedium 19 4 ref_19_4 := by decide +kernel
theorem cert_19_4 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 4 r :=
  ⟨ref_19_4, by decide +kernel, by decide +kernel, margin_19_4⟩

private def ref_19_5 : List ℕ := List.replicate 14 18
private theorem margin_19_5 : 0 < concreteMedium 19 5 ref_19_5 := by decide +kernel
theorem cert_19_5 : ∃ r : List ℕ, r.length = 14 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 5 r :=
  ⟨ref_19_5, by decide +kernel, by decide +kernel, margin_19_5⟩

private def ref_19_6 : List ℕ := List.replicate 13 18
private theorem margin_19_6 : 0 < concreteMedium 19 6 ref_19_6 := by decide +kernel
theorem cert_19_6 : ∃ r : List ℕ, r.length = 13 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 6 r :=
  ⟨ref_19_6, by decide +kernel, by decide +kernel, margin_19_6⟩

private def ref_19_7 : List ℕ := List.replicate 12 18
private theorem margin_19_7 : 0 < concreteMedium 19 7 ref_19_7 := by decide +kernel
theorem cert_19_7 : ∃ r : List ℕ, r.length = 12 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 7 r :=
  ⟨ref_19_7, by decide +kernel, by decide +kernel, margin_19_7⟩

private def ref_19_8 : List ℕ := List.replicate 11 18
private theorem margin_19_8 : 0 < concreteMedium 19 8 ref_19_8 := by decide +kernel
theorem cert_19_8 : ∃ r : List ℕ, r.length = 11 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 8 r :=
  ⟨ref_19_8, by decide +kernel, by decide +kernel, margin_19_8⟩

end KiwiLean.AuditC3
