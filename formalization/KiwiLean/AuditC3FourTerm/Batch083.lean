import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_37_34 : List ℕ := List.replicate 3 36
private theorem margin_37_34 : 0 < concreteMedium 37 34 ref_37_34 := by decide +kernel
theorem cert_37_34 : ∃ r : List ℕ, r.length = 3 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 34 r :=
  ⟨ref_37_34, by decide +kernel, by decide +kernel, margin_37_34⟩

private def ref_37_35 : List ℕ := List.replicate 2 36
private theorem margin_37_35 : 0 < concreteMedium 37 35 ref_37_35 := by decide +kernel
theorem cert_37_35 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 35 r :=
  ⟨ref_37_35, by decide +kernel, by decide +kernel, margin_37_35⟩

private def ref_37_36 : List ℕ := List.replicate 1 36
private theorem margin_37_36 : 0 < concreteMedium 37 36 ref_37_36 := by decide +kernel
theorem cert_37_36 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 37 36 r :=
  ⟨ref_37_36, by decide +kernel, by decide +kernel, margin_37_36⟩

private def ref_38_0 : List ℕ := List.replicate 27 4 ++ List.replicate 11 37
private theorem margin_38_0 : 0 < concreteMedium 38 0 ref_38_0 := by decide +kernel
theorem cert_38_0 : ∃ r : List ℕ, r.length = 38 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 0 r :=
  ⟨ref_38_0, by decide +kernel, by decide +kernel, margin_38_0⟩

private def ref_38_1 : List ℕ := List.replicate 13 4 ++ List.replicate 6 5 ++ List.replicate 18 37
private theorem margin_38_1 : 0 < concreteMedium 38 1 ref_38_1 := by decide +kernel
theorem cert_38_1 : ∃ r : List ℕ, r.length = 37 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 1 r :=
  ⟨ref_38_1, by decide +kernel, by decide +kernel, margin_38_1⟩

private def ref_38_2 : List ℕ := List.replicate 1 4 ++ List.replicate 11 5 ++ List.replicate 3 9 ++ List.replicate 21 37
private theorem margin_38_2 : 0 < concreteMedium 38 2 ref_38_2 := by decide +kernel
theorem cert_38_2 : ∃ r : List ℕ, r.length = 36 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 2 r :=
  ⟨ref_38_2, by decide +kernel, by decide +kernel, margin_38_2⟩

private def ref_38_3 : List ℕ := List.replicate 13 9 ++ List.replicate 22 37
private theorem margin_38_3 : 0 < concreteMedium 38 3 ref_38_3 := by decide +kernel
theorem cert_38_3 : ∃ r : List ℕ, r.length = 35 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 3 r :=
  ⟨ref_38_3, by decide +kernel, by decide +kernel, margin_38_3⟩

private def ref_38_4 : List ℕ := List.replicate 34 37
private theorem margin_38_4 : 0 < concreteMedium 38 4 ref_38_4 := by decide +kernel
theorem cert_38_4 : ∃ r : List ℕ, r.length = 34 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 4 r :=
  ⟨ref_38_4, by decide +kernel, by decide +kernel, margin_38_4⟩

end KiwiLean.AuditC3
