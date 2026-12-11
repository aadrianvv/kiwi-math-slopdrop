import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ref_38_37 : List ℕ := List.replicate 1 37
private theorem margin_38_37 : 0 < concreteMedium 38 37 ref_38_37 := by decide +kernel
theorem cert_38_37 : ∃ r : List ℕ, r.length = 1 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 38 37 r :=
  ⟨ref_38_37, by decide +kernel, by decide +kernel, margin_38_37⟩

private def ref_39_0 : List ℕ := List.replicate 27 4 ++ List.replicate 12 38
private theorem margin_39_0 : 0 < concreteMedium 39 0 ref_39_0 := by decide +kernel
theorem cert_39_0 : ∃ r : List ℕ, r.length = 39 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 0 r :=
  ⟨ref_39_0, by decide +kernel, by decide +kernel, margin_39_0⟩

private def ref_39_1 : List ℕ := List.replicate 13 4 ++ List.replicate 6 5 ++ List.replicate 19 38
private theorem margin_39_1 : 0 < concreteMedium 39 1 ref_39_1 := by decide +kernel
theorem cert_39_1 : ∃ r : List ℕ, r.length = 38 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 1 r :=
  ⟨ref_39_1, by decide +kernel, by decide +kernel, margin_39_1⟩

private def ref_39_2 : List ℕ := List.replicate 11 5 ++ List.replicate 4 9 ++ List.replicate 22 38
private theorem margin_39_2 : 0 < concreteMedium 39 2 ref_39_2 := by decide +kernel
theorem cert_39_2 : ∃ r : List ℕ, r.length = 37 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 2 r :=
  ⟨ref_39_2, by decide +kernel, by decide +kernel, margin_39_2⟩

private def ref_39_3 : List ℕ := List.replicate 14 9 ++ List.replicate 1 37 ++ List.replicate 21 38
private theorem margin_39_3 : 0 < concreteMedium 39 3 ref_39_3 := by decide +kernel
theorem cert_39_3 : ∃ r : List ℕ, r.length = 36 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 3 r :=
  ⟨ref_39_3, by decide +kernel, by decide +kernel, margin_39_3⟩

private def ref_39_4 : List ℕ := List.replicate 35 38
private theorem margin_39_4 : 0 < concreteMedium 39 4 ref_39_4 := by decide +kernel
theorem cert_39_4 : ∃ r : List ℕ, r.length = 35 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 4 r :=
  ⟨ref_39_4, by decide +kernel, by decide +kernel, margin_39_4⟩

private def ref_39_5 : List ℕ := List.replicate 34 38
private theorem margin_39_5 : 0 < concreteMedium 39 5 ref_39_5 := by decide +kernel
theorem cert_39_5 : ∃ r : List ℕ, r.length = 34 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 5 r :=
  ⟨ref_39_5, by decide +kernel, by decide +kernel, margin_39_5⟩

private def ref_39_6 : List ℕ := List.replicate 33 38
private theorem margin_39_6 : 0 < concreteMedium 39 6 ref_39_6 := by decide +kernel
theorem cert_39_6 : ∃ r : List ℕ, r.length = 33 ∧ r.toFinset ⊆ mediumDegrees ∧
    0 < concreteMedium 39 6 r :=
  ⟨ref_39_6, by decide +kernel, by decide +kernel, margin_39_6⟩

end KiwiLean.AuditC3
