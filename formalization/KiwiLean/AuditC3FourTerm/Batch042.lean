import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_27_21 : List ℕ := List.replicate 6 26
private theorem margin_27_21 : 0 < concreteMedium 27 21 ref_27_21 := by decide +kernel
theorem cert_27_21 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 21 r :=
  ⟨ref_27_21, by decide +kernel, by decide +kernel, margin_27_21⟩

private def ref_27_22 : List ℕ := List.replicate 5 26
private theorem margin_27_22 : 0 < concreteMedium 27 22 ref_27_22 := by decide +kernel
theorem cert_27_22 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 22 r :=
  ⟨ref_27_22, by decide +kernel, by decide +kernel, margin_27_22⟩

private def ref_27_23 : List ℕ := List.replicate 4 26
private theorem margin_27_23 : 0 < concreteMedium 27 23 ref_27_23 := by decide +kernel
theorem cert_27_23 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 23 r :=
  ⟨ref_27_23, by decide +kernel, by decide +kernel, margin_27_23⟩

private def ref_27_24 : List ℕ := List.replicate 3 26
private theorem margin_27_24 : 0 < concreteMedium 27 24 ref_27_24 := by decide +kernel
theorem cert_27_24 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 24 r :=
  ⟨ref_27_24, by decide +kernel, by decide +kernel, margin_27_24⟩

private def ref_27_25 : List ℕ := List.replicate 2 26
private theorem margin_27_25 : 0 < concreteMedium 27 25 ref_27_25 := by decide +kernel
theorem cert_27_25 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 25 r :=
  ⟨ref_27_25, by decide +kernel, by decide +kernel, margin_27_25⟩

private def ref_27_26 : List ℕ := List.replicate 1 26
private theorem margin_27_26 : 0 < concreteMedium 27 26 ref_27_26 := by decide +kernel
theorem cert_27_26 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 27 26 r :=
  ⟨ref_27_26, by decide +kernel, by decide +kernel, margin_27_26⟩

private def ref_28_0 : List ℕ := List.replicate 27 4 ++ List.replicate 1 27
private theorem margin_28_0 : 0 < concreteMedium 28 0 ref_28_0 := by decide +kernel
theorem cert_28_0 : ∃ r : List ℕ, r.length = 28 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 0 r :=
  ⟨ref_28_0, by decide +kernel, by decide +kernel, margin_28_0⟩

private def ref_28_1 : List ℕ := List.replicate 14 4 ++ List.replicate 3 5 ++ List.replicate 10 27
private theorem margin_28_1 : 0 < concreteMedium 28 1 ref_28_1 := by decide +kernel
theorem cert_28_1 : ∃ r : List ℕ, r.length = 27 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 28 1 r :=
  ⟨ref_28_1, by decide +kernel, by decide +kernel, margin_28_1⟩

end KiwiLean.AuditC3
