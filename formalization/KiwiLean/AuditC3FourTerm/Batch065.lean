import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_33_28 : List ℕ := List.replicate 5 32
private theorem margin_33_28 : 0 < concreteMedium 33 28 ref_33_28 := by decide +kernel
theorem cert_33_28 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 28 r :=
  ⟨ref_33_28, by decide +kernel, by decide +kernel, margin_33_28⟩

private def ref_33_29 : List ℕ := List.replicate 4 32
private theorem margin_33_29 : 0 < concreteMedium 33 29 ref_33_29 := by decide +kernel
theorem cert_33_29 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 29 r :=
  ⟨ref_33_29, by decide +kernel, by decide +kernel, margin_33_29⟩

private def ref_33_30 : List ℕ := List.replicate 3 32
private theorem margin_33_30 : 0 < concreteMedium 33 30 ref_33_30 := by decide +kernel
theorem cert_33_30 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 30 r :=
  ⟨ref_33_30, by decide +kernel, by decide +kernel, margin_33_30⟩

private def ref_33_31 : List ℕ := List.replicate 2 32
private theorem margin_33_31 : 0 < concreteMedium 33 31 ref_33_31 := by decide +kernel
theorem cert_33_31 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 31 r :=
  ⟨ref_33_31, by decide +kernel, by decide +kernel, margin_33_31⟩

private def ref_33_32 : List ℕ := List.replicate 1 32
private theorem margin_33_32 : 0 < concreteMedium 33 32 ref_33_32 := by decide +kernel
theorem cert_33_32 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 33 32 r :=
  ⟨ref_33_32, by decide +kernel, by decide +kernel, margin_33_32⟩

private def ref_34_0 : List ℕ := List.replicate 27 4 ++ List.replicate 7 33
private theorem margin_34_0 : 0 < concreteMedium 34 0 ref_34_0 := by decide +kernel
theorem cert_34_0 : ∃ r : List ℕ, r.length = 34 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 0 r :=
  ⟨ref_34_0, by decide +kernel, by decide +kernel, margin_34_0⟩

private def ref_34_1 : List ℕ := List.replicate 13 4 ++ List.replicate 5 5 ++ List.replicate 15 33
private theorem margin_34_1 : 0 < concreteMedium 34 1 ref_34_1 := by decide +kernel
theorem cert_34_1 : ∃ r : List ℕ, r.length = 33 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 1 r :=
  ⟨ref_34_1, by decide +kernel, by decide +kernel, margin_34_1⟩

private def ref_34_2 : List ℕ := List.replicate 11 5 ++ List.replicate 3 9 ++ List.replicate 18 33
private theorem margin_34_2 : 0 < concreteMedium 34 2 ref_34_2 := by decide +kernel
theorem cert_34_2 : ∃ r : List ℕ, r.length = 32 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 2 r :=
  ⟨ref_34_2, by decide +kernel, by decide +kernel, margin_34_2⟩

end KiwiLean.AuditC3
