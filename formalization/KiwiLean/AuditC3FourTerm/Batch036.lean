import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_25_24 : List ℕ := List.replicate 1 24
private theorem margin_25_24 : 0 < concreteMedium 25 24 ref_25_24 := by decide +kernel
theorem cert_25_24 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 25 24 r :=
  ⟨ref_25_24, by decide +kernel, by decide +kernel, margin_25_24⟩

private def ref_26_0 : List ℕ := List.replicate 26 4
private theorem margin_26_0 : 0 < concreteMedium 26 0 ref_26_0 := by decide +kernel
theorem cert_26_0 : ∃ r : List ℕ, r.length = 26 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 0 r :=
  ⟨ref_26_0, by decide +kernel, by decide +kernel, margin_26_0⟩

private def ref_26_1 : List ℕ := List.replicate 14 4 ++ List.replicate 3 5 ++ List.replicate 8 25
private theorem margin_26_1 : 0 < concreteMedium 26 1 ref_26_1 := by decide +kernel
theorem cert_26_1 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 1 r :=
  ⟨ref_26_1, by decide +kernel, by decide +kernel, margin_26_1⟩

private def ref_26_2 : List ℕ := List.replicate 12 5 ++ List.replicate 12 25
private theorem margin_26_2 : 0 < concreteMedium 26 2 ref_26_2 := by decide +kernel
theorem cert_26_2 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 2 r :=
  ⟨ref_26_2, by decide +kernel, by decide +kernel, margin_26_2⟩

private def ref_26_3 : List ℕ := List.replicate 10 9 ++ List.replicate 13 25
private theorem margin_26_3 : 0 < concreteMedium 26 3 ref_26_3 := by decide +kernel
theorem cert_26_3 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 3 r :=
  ⟨ref_26_3, by decide +kernel, by decide +kernel, margin_26_3⟩

private def ref_26_4 : List ℕ := List.replicate 22 25
private theorem margin_26_4 : 0 < concreteMedium 26 4 ref_26_4 := by decide +kernel
theorem cert_26_4 : ∃ r : List ℕ, r.length = 22 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 4 r :=
  ⟨ref_26_4, by decide +kernel, by decide +kernel, margin_26_4⟩

private def ref_26_5 : List ℕ := List.replicate 21 25
private theorem margin_26_5 : 0 < concreteMedium 26 5 ref_26_5 := by decide +kernel
theorem cert_26_5 : ∃ r : List ℕ, r.length = 21 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 5 r :=
  ⟨ref_26_5, by decide +kernel, by decide +kernel, margin_26_5⟩

private def ref_26_6 : List ℕ := List.replicate 20 25
private theorem margin_26_6 : 0 < concreteMedium 26 6 ref_26_6 := by decide +kernel
theorem cert_26_6 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 6 r :=
  ⟨ref_26_6, by decide +kernel, by decide +kernel, margin_26_6⟩

end KiwiLean.AuditC3
