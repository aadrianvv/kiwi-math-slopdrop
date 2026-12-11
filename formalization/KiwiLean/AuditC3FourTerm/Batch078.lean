import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_36_30 : List ℕ := List.replicate 6 35
private theorem margin_36_30 : 0 < concreteMedium 36 30 ref_36_30 := by decide +kernel
theorem cert_36_30 : ∃ r : List ℕ, r.length = 6 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 30 r :=
  ⟨ref_36_30, by decide +kernel, by decide +kernel, margin_36_30⟩

private def ref_36_31 : List ℕ := List.replicate 5 35
private theorem margin_36_31 : 0 < concreteMedium 36 31 ref_36_31 := by decide +kernel
theorem cert_36_31 : ∃ r : List ℕ, r.length = 5 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 31 r :=
  ⟨ref_36_31, by decide +kernel, by decide +kernel, margin_36_31⟩

private def ref_36_32 : List ℕ := List.replicate 4 35
private theorem margin_36_32 : 0 < concreteMedium 36 32 ref_36_32 := by decide +kernel
theorem cert_36_32 : ∃ r : List ℕ, r.length = 4 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 32 r :=
  ⟨ref_36_32, by decide +kernel, by decide +kernel, margin_36_32⟩

private def ref_36_33 : List ℕ := List.replicate 3 35
private theorem margin_36_33 : 0 < concreteMedium 36 33 ref_36_33 := by decide +kernel
theorem cert_36_33 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 33 r :=
  ⟨ref_36_33, by decide +kernel, by decide +kernel, margin_36_33⟩

private def ref_36_34 : List ℕ := List.replicate 2 35
private theorem margin_36_34 : 0 < concreteMedium 36 34 ref_36_34 := by decide +kernel
theorem cert_36_34 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 34 r :=
  ⟨ref_36_34, by decide +kernel, by decide +kernel, margin_36_34⟩

private def ref_36_35 : List ℕ := List.replicate 1 35
private theorem margin_36_35 : 0 < concreteMedium 36 35 ref_36_35 := by decide +kernel
theorem cert_36_35 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 35 r :=
  ⟨ref_36_35, by decide +kernel, by decide +kernel, margin_36_35⟩

private def ref_37_0 : List ℕ := List.replicate 27 4 ++ List.replicate 10 36
private theorem margin_37_0 : 0 < concreteMedium 37 0 ref_37_0 := by decide +kernel
theorem cert_37_0 : ∃ r : List ℕ, r.length = 37 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 0 r :=
  ⟨ref_37_0, by decide +kernel, by decide +kernel, margin_37_0⟩

private def ref_37_1 : List ℕ := List.replicate 13 4 ++ List.replicate 5 5 ++ List.replicate 18 36
private theorem margin_37_1 : 0 < concreteMedium 37 1 ref_37_1 := by decide +kernel
theorem cert_37_1 : ∃ r : List ℕ, r.length = 36 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 1 r :=
  ⟨ref_37_1, by decide +kernel, by decide +kernel, margin_37_1⟩

end KiwiLean.AuditC3
