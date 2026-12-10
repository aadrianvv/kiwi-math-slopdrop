module

public import KiwiLean.AuditA3Arithmetic
public import KiwiLean.AuditA3Binary
public import KiwiLean.AuditA3Block
public import KiwiLean.AuditA3Induction
public import KiwiLean.AuditA3LowerRec
public import KiwiLean.AuditA3Product
public import KiwiLean.AuditA3UpperRec

/-! Sharp stabilization onset for the actual maximum root count in
MathOverflow 515610, Question 2. -/

@[expose] public section
namespace KiwiLean.AuditA3

theorem monic_mass_laws {p : ℕ} (hp : p.Prime) : MassLaws p (mass p) (vpFact p) where
  positive := fun {_} hd t => mass_positive _ _ t hp.pos hd
  antitone := fun {_} _ => mass_antitone _ _ hp.pos
  saturation := fun {_} _ _ => mass_eq_one_iff hp
  valuation_zero := vpFact_zero p
  valuation_mono := vpFact_mono hp
  recLower := fun {_ _ _} => mass_recLower hp
  recUpper := mass_recUpper hp
  block := fun {_ _ _} _ hL ht => mass_le_of_block hp hL ht
  product := fun {_ _ _ _} _ _ h => mass_product _ hp.pos h

/-- For all primes and positive degrees, including precision zero, this is the
first and every subsequent precision at which the root-count period holds. -/
theorem sharp_onset {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (k : ℕ) :
    maxRoots p d (k+d) = p^(d-1) * maxRoots p d k ↔
      padicValNat p (d-1).factorial ≤ k := by
  rw [← mass_period_iff hp.pos hd]
  apply sharp_onset_mass hp.two_le (monic_mass_laws hp) _ hd k
  rintro rfl
  exact binaryBridge_of_laws (monic_mass_laws hp)

#print axioms monic_mass_laws
#print axioms sharp_onset
end KiwiLean.AuditA3
