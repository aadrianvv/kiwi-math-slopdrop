import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_25_0 : List ℕ := List.replicate 25 4
private theorem margin_25_0 : 0 < concreteMedium 25 0 ref_25_0 := by decide +kernel
theorem cert_25_0 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 0 r :=
  ⟨ref_25_0, by decide +kernel, by decide +kernel, margin_25_0⟩

private def ref_25_1 : List ℕ := List.replicate 14 4 ++ List.replicate 2 5 ++ List.replicate 8 24
private theorem margin_25_1 : 0 < concreteMedium 25 1 ref_25_1 := by decide +kernel
theorem cert_25_1 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 1 r :=
  ⟨ref_25_1, by decide +kernel, by decide +kernel, margin_25_1⟩

private def ref_25_2 : List ℕ := List.replicate 12 5 ++ List.replicate 11 24
private theorem margin_25_2 : 0 < concreteMedium 25 2 ref_25_2 := by decide +kernel
theorem cert_25_2 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 2 r :=
  ⟨ref_25_2, by decide +kernel, by decide +kernel, margin_25_2⟩

private def ref_25_3 : List ℕ := List.replicate 9 9 ++ List.replicate 13 24
private theorem margin_25_3 : 0 < concreteMedium 25 3 ref_25_3 := by decide +kernel
theorem cert_25_3 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 3 r :=
  ⟨ref_25_3, by decide +kernel, by decide +kernel, margin_25_3⟩

private def ref_25_4 : List ℕ := List.replicate 21 24
private theorem margin_25_4 : 0 < concreteMedium 25 4 ref_25_4 := by decide +kernel
theorem cert_25_4 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 4 r :=
  ⟨ref_25_4, by decide +kernel, by decide +kernel, margin_25_4⟩

private def ref_25_5 : List ℕ := List.replicate 20 24
private theorem margin_25_5 : 0 < concreteMedium 25 5 ref_25_5 := by decide +kernel
theorem cert_25_5 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 5 r :=
  ⟨ref_25_5, by decide +kernel, by decide +kernel, margin_25_5⟩

private def ref_25_6 : List ℕ := List.replicate 19 24
private theorem margin_25_6 : 0 < concreteMedium 25 6 ref_25_6 := by decide +kernel
theorem cert_25_6 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 6 r :=
  ⟨ref_25_6, by decide +kernel, by decide +kernel, margin_25_6⟩

private def ref_25_7 : List ℕ := List.replicate 18 24
private theorem margin_25_7 : 0 < concreteMedium 25 7 ref_25_7 := by decide +kernel
theorem cert_25_7 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 7 r :=
  ⟨ref_25_7, by decide +kernel, by decide +kernel, margin_25_7⟩

end KiwiLean.AuditC3
