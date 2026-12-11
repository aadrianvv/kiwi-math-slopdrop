import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_34_27 : List ℕ := List.replicate 7 33
private theorem margin_34_27 : 0 < concreteMedium 34 27 ref_34_27 := by decide +kernel
theorem cert_34_27 : ∃ r : List ℕ, r.length = 7 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 27 r :=
  ⟨ref_34_27, by decide +kernel, by decide +kernel, margin_34_27⟩

private def ref_34_28 : List ℕ := List.replicate 6 33
private theorem margin_34_28 : 0 < concreteMedium 34 28 ref_34_28 := by decide +kernel
theorem cert_34_28 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 28 r :=
  ⟨ref_34_28, by decide +kernel, by decide +kernel, margin_34_28⟩

private def ref_34_29 : List ℕ := List.replicate 5 33
private theorem margin_34_29 : 0 < concreteMedium 34 29 ref_34_29 := by decide +kernel
theorem cert_34_29 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 29 r :=
  ⟨ref_34_29, by decide +kernel, by decide +kernel, margin_34_29⟩

private def ref_34_30 : List ℕ := List.replicate 4 33
private theorem margin_34_30 : 0 < concreteMedium 34 30 ref_34_30 := by decide +kernel
theorem cert_34_30 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 30 r :=
  ⟨ref_34_30, by decide +kernel, by decide +kernel, margin_34_30⟩

private def ref_34_31 : List ℕ := List.replicate 3 33
private theorem margin_34_31 : 0 < concreteMedium 34 31 ref_34_31 := by decide +kernel
theorem cert_34_31 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 31 r :=
  ⟨ref_34_31, by decide +kernel, by decide +kernel, margin_34_31⟩

private def ref_34_32 : List ℕ := List.replicate 2 33
private theorem margin_34_32 : 0 < concreteMedium 34 32 ref_34_32 := by decide +kernel
theorem cert_34_32 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 32 r :=
  ⟨ref_34_32, by decide +kernel, by decide +kernel, margin_34_32⟩

private def ref_34_33 : List ℕ := List.replicate 1 33
private theorem margin_34_33 : 0 < concreteMedium 34 33 ref_34_33 := by decide +kernel
theorem cert_34_33 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 34 33 r :=
  ⟨ref_34_33, by decide +kernel, by decide +kernel, margin_34_33⟩

private def ref_35_0 : List ℕ := List.replicate 27 4 ++ List.replicate 8 34
private theorem margin_35_0 : 0 < concreteMedium 35 0 ref_35_0 := by decide +kernel
theorem cert_35_0 : ∃ r : List ℕ, r.length = 35 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 0 r :=
  ⟨ref_35_0, by decide +kernel, by decide +kernel, margin_35_0⟩

end KiwiLean.AuditC3
