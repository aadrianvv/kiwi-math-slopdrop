import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_35_33 : List ℕ := List.replicate 2 34
private theorem margin_35_33 : 0 < concreteMedium 35 33 ref_35_33 := by decide +kernel
theorem cert_35_33 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 33 r :=
  ⟨ref_35_33, by decide +kernel, by decide +kernel, margin_35_33⟩

private def ref_35_34 : List ℕ := List.replicate 1 34
private theorem margin_35_34 : 0 < concreteMedium 35 34 ref_35_34 := by decide +kernel
theorem cert_35_34 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 35 34 r :=
  ⟨ref_35_34, by decide +kernel, by decide +kernel, margin_35_34⟩

private def ref_36_0 : List ℕ := List.replicate 27 4 ++ List.replicate 9 35
private theorem margin_36_0 : 0 < concreteMedium 36 0 ref_36_0 := by decide +kernel
theorem cert_36_0 : ∃ r : List ℕ, r.length = 36 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 0 r :=
  ⟨ref_36_0, by decide +kernel, by decide +kernel, margin_36_0⟩

private def ref_36_1 : List ℕ := List.replicate 13 4 ++ List.replicate 5 5 ++ List.replicate 17 35
private theorem margin_36_1 : 0 < concreteMedium 36 1 ref_36_1 := by decide +kernel
theorem cert_36_1 : ∃ r : List ℕ, r.length = 35 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 1 r :=
  ⟨ref_36_1, by decide +kernel, by decide +kernel, margin_36_1⟩

private def ref_36_2 : List ℕ := List.replicate 1 4 ++ List.replicate 11 5 ++ List.replicate 3 9 ++ List.replicate 19 35
private theorem margin_36_2 : 0 < concreteMedium 36 2 ref_36_2 := by decide +kernel
theorem cert_36_2 : ∃ r : List ℕ, r.length = 34 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 2 r :=
  ⟨ref_36_2, by decide +kernel, by decide +kernel, margin_36_2⟩

private def ref_36_3 : List ℕ := List.replicate 13 9 ++ List.replicate 20 35
private theorem margin_36_3 : 0 < concreteMedium 36 3 ref_36_3 := by decide +kernel
theorem cert_36_3 : ∃ r : List ℕ, r.length = 33 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 3 r :=
  ⟨ref_36_3, by decide +kernel, by decide +kernel, margin_36_3⟩

private def ref_36_4 : List ℕ := List.replicate 32 35
private theorem margin_36_4 : 0 < concreteMedium 36 4 ref_36_4 := by decide +kernel
theorem cert_36_4 : ∃ r : List ℕ, r.length = 32 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 4 r :=
  ⟨ref_36_4, by decide +kernel, by decide +kernel, margin_36_4⟩

private def ref_36_5 : List ℕ := List.replicate 31 35
private theorem margin_36_5 : 0 < concreteMedium 36 5 ref_36_5 := by decide +kernel
theorem cert_36_5 : ∃ r : List ℕ, r.length = 31 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 36 5 r :=
  ⟨ref_36_5, by decide +kernel, by decide +kernel, margin_36_5⟩

end KiwiLean.AuditC3
