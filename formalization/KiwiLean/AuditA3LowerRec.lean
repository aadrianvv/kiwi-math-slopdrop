module

public import KiwiLean.AuditA3Packing
public import KiwiLean.AuditA3SplitCount

/-! Realize every admissible split by placing maximizing polynomials in distinct
first residue classes. -/

@[expose] public section
namespace KiwiLean.AuditA3

theorem mass_recLower {p : ℕ} (hp : p.Prime) {d t : ℕ} {parts : List ℕ}
    (_hd : 0 < d) (ht : 0 < t) (hs : Split p d parts) :
    splitScore (mass p) t parts / (p : ℚ) ≤ mass p d t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨L,hlen,hscore⟩ := exists_packed_maximizers hp n hs
  let roots := assembleRoots p L
  have hc (i : Fin p) : residueRoots i roots = L i := residueRoots_assembleRoots hp.pos L i
  have hd : roots.length = d := by
    rw [← sum_residueRoots_length hp.pos roots]
    simpa only [hc] using hlen
  have he := split_count_normalized hp n roots
  simp only [hc, hscore] at he
  have hb := rootCount_le_maxRoots p d (n+1) (splitPolynomial roots)
    (monic_splitPolynomial roots) ((natDegree_splitPolynomial roots).trans hd)
  rw [← he, mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne_zero)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)

#print axioms mass_recLower
end KiwiLean.AuditA3
