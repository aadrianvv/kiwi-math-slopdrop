import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_24_0 : List ℕ := List.replicate 24 4
private theorem margin_24_0 : 0 < concreteMedium 24 0 ref_24_0 := by decide +kernel
theorem cert_24_0 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 0 r :=
  ⟨ref_24_0, by decide +kernel, by decide +kernel, margin_24_0⟩

private def ref_24_1 : List ℕ := List.replicate 14 4 ++ List.replicate 2 5 ++ List.replicate 7 23
private theorem margin_24_1 : 0 < concreteMedium 24 1 ref_24_1 := by decide +kernel
theorem cert_24_1 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 1 r :=
  ⟨ref_24_1, by decide +kernel, by decide +kernel, margin_24_1⟩

private def ref_24_2 : List ℕ := List.replicate 12 5 ++ List.replicate 10 23
private theorem margin_24_2 : 0 < concreteMedium 24 2 ref_24_2 := by decide +kernel
theorem cert_24_2 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 2 r :=
  ⟨ref_24_2, by decide +kernel, by decide +kernel, margin_24_2⟩

private def ref_24_3 : List ℕ := List.replicate 9 9 ++ List.replicate 1 22 ++ List.replicate 11 23
private theorem margin_24_3 : 0 < concreteMedium 24 3 ref_24_3 := by decide +kernel
theorem cert_24_3 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 3 r :=
  ⟨ref_24_3, by decide +kernel, by decide +kernel, margin_24_3⟩

private def ref_24_4 : List ℕ := List.replicate 20 23
private theorem margin_24_4 : 0 < concreteMedium 24 4 ref_24_4 := by decide +kernel
theorem cert_24_4 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 4 r :=
  ⟨ref_24_4, by decide +kernel, by decide +kernel, margin_24_4⟩

private def ref_24_5 : List ℕ := List.replicate 19 23
private theorem margin_24_5 : 0 < concreteMedium 24 5 ref_24_5 := by decide +kernel
theorem cert_24_5 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 5 r :=
  ⟨ref_24_5, by decide +kernel, by decide +kernel, margin_24_5⟩

private def ref_24_6 : List ℕ := List.replicate 18 23
private theorem margin_24_6 : 0 < concreteMedium 24 6 ref_24_6 := by decide +kernel
theorem cert_24_6 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 6 r :=
  ⟨ref_24_6, by decide +kernel, by decide +kernel, margin_24_6⟩

private def ref_24_7 : List ℕ := List.replicate 17 23
private theorem margin_24_7 : 0 < concreteMedium 24 7 ref_24_7 := by decide +kernel
theorem cert_24_7 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 24 7 r :=
  ⟨ref_24_7, by decide +kernel, by decide +kernel, margin_24_7⟩

end KiwiLean.AuditC3
