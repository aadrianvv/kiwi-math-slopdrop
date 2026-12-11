import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_26_23 : List ℕ := List.replicate 3 25
private theorem margin_26_23 : 0 < concreteMedium 26 23 ref_26_23 := by decide +kernel
theorem cert_26_23 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 23 r :=
  ⟨ref_26_23, by decide +kernel, by decide +kernel, margin_26_23⟩

private def ref_26_24 : List ℕ := List.replicate 2 25
private theorem margin_26_24 : 0 < concreteMedium 26 24 ref_26_24 := by decide +kernel
theorem cert_26_24 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 24 r :=
  ⟨ref_26_24, by decide +kernel, by decide +kernel, margin_26_24⟩

private def ref_26_25 : List ℕ := List.replicate 1 25
private theorem margin_26_25 : 0 < concreteMedium 26 25 ref_26_25 := by decide +kernel
theorem cert_26_25 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 26 25 r :=
  ⟨ref_26_25, by decide +kernel, by decide +kernel, margin_26_25⟩

private def ref_27_0 : List ℕ := List.replicate 27 4
private theorem margin_27_0 : 0 < concreteMedium 27 0 ref_27_0 := by decide +kernel
theorem cert_27_0 : ∃ r : List ℕ, r.length = 27 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 0 r :=
  ⟨ref_27_0, by decide +kernel, by decide +kernel, margin_27_0⟩

private def ref_27_1 : List ℕ := List.replicate 14 4 ++ List.replicate 3 5 ++ List.replicate 9 26
private theorem margin_27_1 : 0 < concreteMedium 27 1 ref_27_1 := by decide +kernel
theorem cert_27_1 : ∃ r : List ℕ, r.length = 26 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 1 r :=
  ⟨ref_27_1, by decide +kernel, by decide +kernel, margin_27_1⟩

private def ref_27_2 : List ℕ := List.replicate 12 5 ++ List.replicate 13 26
private theorem margin_27_2 : 0 < concreteMedium 27 2 ref_27_2 := by decide +kernel
theorem cert_27_2 : ∃ r : List ℕ, r.length = 25 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 2 r :=
  ⟨ref_27_2, by decide +kernel, by decide +kernel, margin_27_2⟩

private def ref_27_3 : List ℕ := List.replicate 10 9 ++ List.replicate 14 26
private theorem margin_27_3 : 0 < concreteMedium 27 3 ref_27_3 := by decide +kernel
theorem cert_27_3 : ∃ r : List ℕ, r.length = 24 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 3 r :=
  ⟨ref_27_3, by decide +kernel, by decide +kernel, margin_27_3⟩

private def ref_27_4 : List ℕ := List.replicate 23 26
private theorem margin_27_4 : 0 < concreteMedium 27 4 ref_27_4 := by decide +kernel
theorem cert_27_4 : ∃ r : List ℕ, r.length = 23 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 4 r :=
  ⟨ref_27_4, by decide +kernel, by decide +kernel, margin_27_4⟩

end KiwiLean.AuditC3
