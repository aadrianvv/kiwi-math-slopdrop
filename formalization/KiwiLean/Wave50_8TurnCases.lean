module

public import KiwiLean.Wave50_8Words
public import KiwiLean.Wave50_8DivisorLimit

/-!
# Turns and boundary cuts in oriented paths

Cuts are one-based. A turn with side lengths `a` and `b` lies at position
`a+1`, between cut positions `a` and `a+1`.
-/

@[expose] public section

namespace KiwiLean.Wave50_8

open Wave50_8DivisorLimit

/-- A turn has opposite orientations on its two incident edges. -/
def IsCutTurn (m : ℕ) (I : Finset ℕ) (a b : ℕ) : Prop :=
  a + b + 1 = m ∧ (a ∈ I ↔ a + 1 ∉ I)

/-- Complement only the allowed one-based cut positions. -/
def cutComplement (m : ℕ) (I : Finset ℕ) : Finset ℕ :=
  Finset.Ico 1 m \ I

theorem cutComplement_involution {m : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Ico 1 m) : cutComplement m (cutComplement m I) = I :=
  Finset.sdiff_sdiff_eq_self hI

/-- Sampling only the legal cuts commutes with reversing all orientations. -/
theorem scaledCuts_cutComplement {n d : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Ico 1 n) (hd : d ≠ 0) (hdvd : d ∣ n) :
    scaledCuts d (cutComplement n I) = cutComplement (n / d) (scaledCuts d I) := by
  unfold cutComplement
  rw [scaledCuts_eq_filter Finset.sdiff_subset hd hdvd, scaledCuts_eq_filter hI hd hdvd]
  ext j
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  have hlegal : j ∈ Finset.Ico 1 (n / d) → d * j ∈ Finset.Ico 1 n := by
    intro hj
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
    apply Finset.mem_Ico.mpr
    exact ⟨Nat.mul_pos (Nat.pos_of_ne_zero hd) hlo,
      (Nat.mul_lt_mul_of_pos_left hhi (Nat.pos_of_ne_zero hd)).trans_eq
        (Nat.mul_div_cancel' hdvd)⟩
  tauto

/-- The two cut positions at each end of the path. -/
def boundaryEdges (m : ℕ) : Finset ℕ := {1, 2, m - 2, m - 1}

/-- No cut at distance one or two from an endpoint is sampled by a divisor greater than two. -/
theorem scaledCuts_boundary_eq_empty {m d : ℕ} {D : Finset ℕ}
    (hm : 3 ≤ m) (hd : 2 < d) (hdvd : d ∣ m) (hD : D ⊆ boundaryEdges m) :
    scaledCuts d D = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hc := hD ((mem_scaledCuts_iff (by omega)).mp hj)
  have hmul : d ∣ d * j := dvd_mul_right _ _
  simp only [boundaryEdges, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with h | h | h | h
  · rw [h] at hmul
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 1) (by omega : 1 < d)) hmul
  · rw [h] at hmul
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2) hd) hmul
  · rw [h] at hmul
    have h₂ := Nat.dvd_sub hdvd hmul
    rw [show m - (m - 2) = 2 by omega] at h₂
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2) hd) h₂
  · rw [h] at hmul
    have h₁ := Nat.dvd_sub hdvd hmul
    rw [show m - (m - 1) = 1 by omega] at h₁
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 1) (by omega : 1 < d)) h₁

/-- Boundary widths leave an increasing middle and identify the two connecting
descents whenever the corresponding fringe is present. -/
structure BoundaryCuts (m : ℕ) (D : Finset ℕ) (a b : ℕ) : Prop where
  left_le : a ≤ 2
  right_le : b ≤ 2
  width_pos : 1 ≤ a + b
  middle_asc : ∀ j, a < j → j < m - b → j ∉ D
  left_cut : 0 < a → a ∈ D
  right_cut : 0 < b → m - b ∈ D

theorem cutComplement_nontrivial {m : ℕ} {I : Finset ℕ}
    (hI : I ∈ nontrivialCuts m) : cutComplement m I ∈ nontrivialCuts m := by
  obtain ⟨hsub, hne, hproper⟩ := mem_nontrivialCuts_iff.mp hI
  apply mem_nontrivialCuts_iff.mpr
  refine ⟨Finset.sdiff_subset, Finset.sdiff_nonempty.mpr ?_, ?_⟩
  · exact fun h => hproper (le_antisymm hsub h)
  · intro he
    obtain ⟨i, hi⟩ := hne
    exact (Finset.mem_sdiff.mp (he ▸ hsub hi)).2 hi

private theorem hasCuts_reverse_values {m : ℕ} {I : Finset ℕ}
    {p : Equiv.Perm (Fin m)} (hp : HasCuts (· ∈ I) p) :
    HasCuts (· ∈ cutComplement m I) (p.trans Fin.revPerm) := by
  intro i j hij
  have hj : j.val ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, j.isLt⟩
  simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev,
    cutComplement, Finset.mem_sdiff, hj, true_and]
  constructor
  · exact fun h hI => h.asymm ((hp i j hij).mpr hI)
  · intro h
    have hne : i ≠ j := fun he => by simp [he] at hij
    have hle := not_lt.mp (fun hlt => h ((hp i j hij).mp hlt))
    exact lt_of_le_of_ne hle (fun he => hne (p.injective he))

/-- Complementing all edge directions preserves exact descent-class counts. -/
theorem beta_cutComplement {m : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Ico 1 m) : beta m (cutComplement m I) = beta m I := by
  have hinv := cutComplement_involution hI
  symm
  apply Nat.card_congr
  refine
    { toFun := fun p => ⟨p.val.trans Fin.revPerm, hasCuts_reverse_values p.property⟩
      invFun := fun p => ⟨p.val.trans Fin.revPerm,
        by simpa only [hinv] using hasCuts_reverse_values p.property⟩
      left_inv := fun p => Subtype.ext (Equiv.ext fun i => ?_)
      right_inv := fun p => Subtype.ext (Equiv.ext fun i => ?_) } <;>
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]

private theorem cut_mem_iff_at_left (I : Finset ℕ) {start stop i : ℕ}
    (hstep : ∀ j, start ≤ j → j + 1 < stop → (j ∈ I ↔ j + 1 ∈ I))
    (hsi : start ≤ i) (hi : i < stop) : i ∈ I ↔ start ∈ I := by
  refine Nat.le_induction (P := fun j _ => j < stop → (j ∈ I ↔ start ∈ I))
    (fun _ => Iff.rfl) ?_ i hsi hi
  intro j hsj ih hj
  exact (hstep j hsj hj).symm.trans (ih (by omega))

/-- Every nontrivial exact descent set has a turn with a vertex on each side. -/
theorem exists_cutTurn {m : ℕ} {I : Finset ℕ}
    (hI : I ∈ nontrivialCuts m) :
    ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ IsCutTurn m I a b := by
  classical
  by_contra hno
  have hstep (j : ℕ) (hj : 1 ≤ j) (hj' : j + 1 < m) :
      j ∈ I ↔ j + 1 ∈ I := by
    have h : ¬ (j ∈ I ↔ j + 1 ∉ I) := fun he =>
      hno ⟨j, m - (j + 1), hj, by omega, ⟨by omega, he⟩⟩
    by_cases ha : j ∈ I <;> by_cases hb : j + 1 ∈ I <;> simp_all
  obtain ⟨hsub, ⟨j, hj⟩, hproper⟩ := mem_nontrivialCuts_iff.mp hI
  have hj_bounds := Finset.mem_Ico.mp (hsub hj)
  have hfirst : 1 ∈ I := (cut_mem_iff_at_left I hstep hj_bounds.1 hj_bounds.2).mp hj
  apply hproper
  refine le_antisymm hsub ?_
  intro j hj
  have hj_bounds := Finset.mem_Ico.mp hj
  exact (cut_mem_iff_at_left I hstep hj_bounds.1 hj_bounds.2).mpr hfirst

private theorem boundaryCut_widths {m : ℕ} {D : Finset ℕ}
    (hm : 20 ≤ m) (hne : D.Nonempty) (hD : D ⊆ boundaryEdges m) :
    ∃ a b, BoundaryCuts m D a b := by
  let a : ℕ := if 2 ∈ D then 2 else if 1 ∈ D then 1 else 0
  let b : ℕ := if m - 2 ∈ D then 2 else if m - 1 ∈ D then 1 else 0
  have left (j : ℕ) (hj : j ∈ D) (hsmall : j = 1 ∨ j = 2) : j ≤ a := by
    rcases hsmall with rfl | rfl
    · by_cases h : 2 ∈ D <;> simp [a, h, hj]
    · simp [a, hj]
  have right (j : ℕ) (hj : j ∈ D) (hlarge : j = m - 2 ∨ j = m - 1) :
      m - b ≤ j := by
    rcases hlarge with rfl | rfl
    · simp [b, hj]
    · by_cases h : m - 2 ∈ D <;> simp [b, h, hj]
      omega
  have hD' (j : ℕ) (hj : j ∈ D) :
      (j = 1 ∨ j = 2) ∨ (j = m - 2 ∨ j = m - 1) := by
    simpa [boundaryEdges, or_assoc] using hD hj
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h2 : 2 ∈ D <;> by_cases h1 : 1 ∈ D <;> simp [a, h1, h2]
  · by_cases h2 : m - 2 ∈ D <;> by_cases h1 : m - 1 ∈ D <;> simp [b, h1, h2]
  · obtain ⟨j, hj⟩ := hne
    rcases hD' j hj with hsmall | hlarge
    · have := left j hj hsmall
      omega
    · have := right j hj hlarge
      omega
  · intro j hleft hright hj
    rcases hD' j hj with hsmall | hlarge
    · exact (not_le_of_gt hleft) (left j hj hsmall)
    · exact (not_le_of_gt hright) (right j hj hlarge)
  · intro ha
    by_cases h2 : 2 ∈ D <;> by_cases h1 : 1 ∈ D <;> simp_all [a]
  · intro hb
    by_cases h2 : m - 2 ∈ D <;> by_cases h1 : m - 1 ∈ D <;> simp_all [b]

/-- Either an interior turn has at least three vertices on both sides, or
there is a choice of orientation in which every descent lies at the boundary. -/
theorem interior_cutTurn_or_boundary {m : ℕ} {I : Finset ℕ}
    (hm : 20 ≤ m) (hI : I ∈ nontrivialCuts m) :
    (∃ a b, 3 ≤ a ∧ 3 ≤ b ∧ IsCutTurn m I a b) ∨
      ∃ D a b, (D = I ∨ D = cutComplement m I) ∧ D ∈ nontrivialCuts m ∧
        D ⊆ boundaryEdges m ∧ BoundaryCuts m D a b := by
  classical
  by_cases hturn : ∃ a b, 3 ≤ a ∧ 3 ≤ b ∧ IsCutTurn m I a b
  · exact Or.inl hturn
  apply Or.inr
  have hstep (j : ℕ) (hj : 3 ≤ j) (hj' : j + 1 < m - 2) :
      j ∈ I ↔ j + 1 ∈ I := by
    have h : ¬ (j ∈ I ↔ j + 1 ∉ I) := fun he =>
      hturn ⟨j, m - (j + 1), hj, by omega, ⟨by omega, he⟩⟩
    by_cases ha : j ∈ I <;> by_cases hb : j + 1 ∈ I <;> simp_all
  let D := if 3 ∈ I then cutComplement m I else I
  have hDchoose : D = I ∨ D = cutComplement m I := by
    dsimp [D]
    split <;> simp
  have hDnontrivial : D ∈ nontrivialCuts m := by
    dsimp [D]
    split
    · exact cutComplement_nontrivial hI
    · exact hI
  have hDsub : D ⊆ boundaryEdges m := by
    intro j hj
    have hj_bounds := Finset.mem_Ico.mp ((mem_nontrivialCuts_iff.mp hDnontrivial).1 hj)
    by_contra hbad
    simp [boundaryEdges] at hbad
    have he := cut_mem_iff_at_left I hstep (i := j) (by omega) (by omega)
    by_cases h : 3 ∈ I
    · have hjnot := (Finset.mem_sdiff.mp (show j ∈ cutComplement m I by simpa [D, h] using hj)).2
      exact hjnot (he.mpr h)
    · exact h (he.mp (by simpa [D, h] using hj))
  obtain ⟨a, b, hwidth⟩ := boundaryCut_widths hm
    (mem_nontrivialCuts_iff.mp hDnontrivial).2.1 hDsub
  exact ⟨D, a, b, hDchoose, hDnontrivial, hDsub, hwidth⟩

/-- A boundary orientation of width one consists of exactly one endpoint cut. -/
theorem boundary_singleton_of_width_one {m a b : ℕ} {D : Finset ℕ}
    (hm : 20 ≤ m) (hD : D ⊆ Finset.Ico 1 m) (h : BoundaryCuts m D a b)
    (hwidth : a + b = 1) : D = {1} ∨ D = {m - 1} := by
  have hab : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Or.inl (Finset.eq_singleton_iff_unique_mem.mpr ⟨h.left_cut (by omega), ?_⟩)
    intro j hj
    have hj' := Finset.mem_Ico.mp (hD hj)
    by_contra hne
    exact h.middle_asc j (by omega) (by omega) hj
  · refine Or.inr (Finset.eq_singleton_iff_unique_mem.mpr ⟨h.right_cut (by omega), ?_⟩)
    intro j hj
    have hj' := Finset.mem_Ico.mp (hD hj)
    by_contra hne
    exact h.middle_asc j (by omega) (by omega) hj

#print axioms beta_cutComplement
#print axioms scaledCuts_cutComplement
#print axioms scaledCuts_boundary_eq_empty
#print axioms exists_cutTurn
#print axioms interior_cutTurn_or_boundary
#print axioms boundary_singleton_of_width_one

end KiwiLean.Wave50_8
