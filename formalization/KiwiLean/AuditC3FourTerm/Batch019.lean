import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_19_17 : List ℕ := List.replicate 2 18
private theorem margin_19_17 : 0 < concreteMedium 19 17 ref_19_17 := by decide +kernel
theorem cert_19_17 : ∃ r : List ℕ, r.length = 2 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 17 r :=
  ⟨ref_19_17, by decide +kernel, by decide +kernel, margin_19_17⟩

private def ref_19_18 : List ℕ := List.replicate 1 18
private theorem margin_19_18 : 0 < concreteMedium 19 18 ref_19_18 := by decide +kernel
theorem cert_19_18 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 19 18 r :=
  ⟨ref_19_18, by decide +kernel, by decide +kernel, margin_19_18⟩

private def ref_20_0 : List ℕ := List.replicate 20 4
private theorem margin_20_0 : 0 < concreteMedium 20 0 ref_20_0 := by decide +kernel
theorem cert_20_0 : ∃ r : List ℕ, r.length = 20 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 0 r :=
  ⟨ref_20_0, by decide +kernel, by decide +kernel, margin_20_0⟩

private def ref_20_1 : List ℕ := List.replicate 16 4 ++ List.replicate 3 19
private theorem margin_20_1 : 0 < concreteMedium 20 1 ref_20_1 := by decide +kernel
theorem cert_20_1 : ∃ r : List ℕ, r.length = 19 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 1 r :=
  ⟨ref_20_1, by decide +kernel, by decide +kernel, margin_20_1⟩

private def ref_20_2 : List ℕ := List.replicate 12 5 ++ List.replicate 6 19
private theorem margin_20_2 : 0 < concreteMedium 20 2 ref_20_2 := by decide +kernel
theorem cert_20_2 : ∃ r : List ℕ, r.length = 18 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 2 r :=
  ⟨ref_20_2, by decide +kernel, by decide +kernel, margin_20_2⟩

private def ref_20_3 : List ℕ := List.replicate 7 9 ++ List.replicate 10 19
private theorem margin_20_3 : 0 < concreteMedium 20 3 ref_20_3 := by decide +kernel
theorem cert_20_3 : ∃ r : List ℕ, r.length = 17 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 3 r :=
  ⟨ref_20_3, by decide +kernel, by decide +kernel, margin_20_3⟩

private def ref_20_4 : List ℕ := List.replicate 16 19
private theorem margin_20_4 : 0 < concreteMedium 20 4 ref_20_4 := by decide +kernel
theorem cert_20_4 : ∃ r : List ℕ, r.length = 16 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 4 r :=
  ⟨ref_20_4, by decide +kernel, by decide +kernel, margin_20_4⟩

private def ref_20_5 : List ℕ := List.replicate 15 19
private theorem margin_20_5 : 0 < concreteMedium 20 5 ref_20_5 := by decide +kernel
theorem cert_20_5 : ∃ r : List ℕ, r.length = 15 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 20 5 r :=
  ⟨ref_20_5, by decide +kernel, by decide +kernel, margin_20_5⟩

end KiwiLean.AuditC3
