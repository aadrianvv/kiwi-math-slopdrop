module

public import KiwiLean.AuditA3MassLaws
public import KiwiLean.AuditA3SplitCount

/-! The upper residue recurrence for optimal normalized root counts. -/

@[expose] public section
namespace KiwiLean.AuditA3

private theorem sum_filter_positive (l : List ℕ) :
    (l.filter fun a => decide (0 < a)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases a <;> simp [ih]

private theorem sum_map_filter_positive {M : Type*} [AddMonoid M]
    (l : List ℕ) (f : ℕ → M) :
    ((l.filter fun a => decide (0 < a)).map f).sum =
      (l.map fun a => if a = 0 then 0 else f a).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases a <;> simp [ih]

/-- The mass of a maximizing split polynomial is bounded by the best
score of its positive-degree residue groups. -/
theorem mass_recUpper {p : ℕ} (hp : p.Prime)
    ⦃d t : ℕ⦄ ⦃z : ℚ⦄ (_hd : 0 < d) (ht : 0 < t)
    (hbound : ∀ parts, Split p d parts → splitScore (mass p) t parts ≤ z) :
    mass p d t ≤ z / (p : ℚ) := by
  cases t with
  | zero => omega
  | succ n =>
    obtain ⟨L,hL,hmax⟩ := maxRoots_attained_split hp d (n+1)
    let deg (i : Fin p) : ℕ := (residueRoots i L).length
    let parts := (List.ofFn deg).filter (fun a => decide (0 < a))
    have hs : Split p d parts := by
      refine ⟨(List.length_filter_le _ _).trans_eq List.length_ofFn, ?_, ?_⟩
      · intro a ha
        exact of_decide_eq_true (List.mem_filter.mp ha).2
      · change ((List.ofFn deg).filter (fun a => decide (0 < a))).sum = d
        rw [sum_filter_positive, List.sum_ofFn]
        exact (sum_residueRoots_length hp.pos L).trans hL
    have hscore : splitScore (mass p) (n+1) parts =
        ∑ i : Fin p, if deg i = 0 then 0 else mass p (deg i) (n+1-deg i) := by
      unfold splitScore
      change ((List.ofFn deg).filter (fun a => decide (0 < a)) |>.map
        (fun a => mass p a (n+1-a))).sum = _
      rw [sum_map_filter_positive, List.map_ofFn, List.sum_ofFn]
      rfl
    have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
    apply (le_div_iff₀ hpQ).mpr
    have h := split_count_normalized hp n L
    rw [hmax] at h
    calc
      _ = ∑ i : Fin p, if deg i = 0 then 0 else
          (rootCount p (n+1-deg i) (splitPolynomial (residueRoots i L)) : ℚ) /
            (p : ℚ)^(n+1-deg i) := (mul_comm _ _).trans h
      _ ≤ ∑ i : Fin p, if deg i = 0 then 0 else mass p (deg i) (n+1-deg i) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs
        · rfl
        · unfold mass
          apply div_le_div_of_nonneg_right _ (pow_nonneg hpQ.le _)
          exact_mod_cast rootCount_le_maxRoots p (deg i) (n+1-deg i) _
            (monic_splitPolynomial _) (natDegree_splitPolynomial _)
      _ = splitScore (mass p) (n+1) parts := hscore.symm
      _ ≤ z := hbound parts hs

#print axioms mass_recUpper

end KiwiLean.AuditA3
