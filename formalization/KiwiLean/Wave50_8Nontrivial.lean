module
public import KiwiLean.Wave50_8DivisorLimit
public import KiwiLean.Wave50_8Runs
public import KiwiLean.Wave50_8Words

/-! Nontrivial exact descent classes yield inverse words with at least one break. -/

@[expose] public section

namespace KiwiLean.Wave50_8

open Wave50_8DivisorLimit

private theorem indices_of_cut {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) :
    ∃ a b : Fin n, a.val + 1 = b.val ∧ b.val = j := by
  obtain ⟨hpos, hlt⟩ := Finset.mem_Ico.mp hj
  exact ⟨⟨j - 1, by omega⟩, ⟨j, hlt⟩, by simpa using Nat.sub_add_cancel hpos, rfl⟩

/-- The inverse word of a permutation with a nontrivial descent set has
neither increasing nor decreasing order. -/
theorem inverseWord_nonmonotone {n : ℕ} {I : Finset ℕ} {p : Equiv.Perm (Fin n)}
    (hI : I ∈ nontrivialCuts n) (hp : HasCuts (· ∈ I) p) :
    (¬ (inverseWord p).IsChain (· < ·)) ∧ (¬ (inverseWord p).IsChain (· > ·)) := by
  obtain ⟨hsub, hnonempty, hproper⟩ := mem_nontrivialCuts_iff.mp hI
  constructor
  · intro hmono
    obtain ⟨j, hj⟩ := hnonempty
    obtain ⟨a, b, hab, hb⟩ := indices_of_cut (hsub hj)
    have hdesc : p b < p a := (hp a b hab).mpr (hb ▸ hj)
    have horder := List.pairwise_ofFn.mp hmono.pairwise hdesc
    simp only [Equiv.symm_apply_apply] at horder
    omega
  · intro hmono
    obtain ⟨j, hj, hjnot⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hproper⟩)
    obtain ⟨a, b, hab, hb⟩ := indices_of_cut hj
    have hne : a ≠ b := fun h => by simp [h] at hab
    have hnlt : ¬ p b < p a := fun h => hjnot (hb ▸ (hp a b hab).mp h)
    have hasc : p a < p b :=
      lt_of_le_of_ne (not_lt.mp hnlt) (fun eq => hne (p.injective eq))
    have horder := List.pairwise_ofFn.mp hmono.pairwise hasc
    simp only [Equiv.symm_apply_apply] at horder
    omega

theorem inverseWord_breakCount_pos {n : ℕ} {I : Finset ℕ} {p : Equiv.Perm (Fin n)}
    (hI : I ∈ nontrivialCuts n) (hp : HasCuts (· ∈ I) p) :
    0 < breakCount (inverseWord p) := by
  obtain ⟨hu, hd⟩ := inverseWord_nonmonotone hI hp
  exact breakCount_pos_of_nonmonotone (inverseWord_nodup p) hu hd

#print axioms inverseWord_nonmonotone
#print axioms inverseWord_breakCount_pos

end KiwiLean.Wave50_8
