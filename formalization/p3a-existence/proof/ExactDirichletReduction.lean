import EulerDirichlet
namespace KiwiLean.P3a
open PowerSeries Polynomial ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable def formalUnitOfSeries (B : PowerSeries ℤ)
    (hB : PowerSeries.constantCoeff B = 1) : (PowerSeries ℤ)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hB]; exact isUnit_one)).unit

@[simp] theorem coe_formalUnitOfSeries (B : PowerSeries ℤ) (hB : PowerSeries.constantCoeff B = 1) :
    (formalUnitOfSeries B hB : PowerSeries ℤ) = B := IsUnit.unit_spec _

/-- Starting from the actual representations, derive the finite
Euler packet and the exact Dirichlet equation for logarithmic coefficients
after Möbius inversion. -/
theorem normalized_counts_dirichlet_reduction {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N C : ℕ) (hc : 0 < C) (hcount : ∀ n ≥ N, repCount w A n = C) :
    ∃ (B : PowerSeries ℤ) (hB : PowerSeries.constantCoeff B = 1)
      (E : Multiset (ℕ × ℤ)) (hE : ∀ a ∈ E, 0 < a.1),
      (E.map Prod.snd).sum = -1 ∧
      (∑ i, divisorDelta (w i) (hw i).ne' (w i)) *
        (logArithmetic (formalUnitOfSeries B hB) * μ) =
          (E.attach.map (fun a => (a.val.2 : ℤ) •
            divisorDelta a.val.1 (hE a.val a.2).ne' (-(a.val.1 : ℤ)))).sum := by
  obtain ⟨_,R,_,B,_,hR,hR1,_,hB,_,hF,hRt,_⟩ :=
    normalized_counts_cyclotomic_reduction w hw A hA N C hc hcount
  obtain ⟨E,hE,hs,hprod⟩ := torsion_quotient_formal_euler R hR hR1 hRt
  refine ⟨B,hB,E,hE,hs,?_⟩
  apply weighted_log_dirichlet w hw _ E hE
  rw [hprod]
  apply (mul_right_injective (binomialFormalUnit 1))
  dsimp only
  rw [mul_comm (binomialFormalUnit 1) (polyFormalUnit R hR / binomialFormalUnit 1), div_mul_cancel]
  apply Units.ext
  rw [Units.val_mul, Units.coe_prod]
  simp only [Units.coe_map, coe_formalUnitOfSeries,
    coe_polyFormalUnit, binomialFormalUnit_val 1 Nat.one_pos, pow_one]
  exact hF

#print axioms normalized_counts_dirichlet_reduction
end KiwiLean.P3a
