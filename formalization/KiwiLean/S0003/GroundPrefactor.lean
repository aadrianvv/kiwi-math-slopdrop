import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Quantitative algebra of the ground-state survival prefactor. Here
A is volume times the square of the mean ground-state amplitude, p is
the time-one survival probability, and E is the scaled smoothing error.
No manifold heat-kernel domination or gap theorem is assumed proved. -/
namespace KiwiLean.S0003
noncomputable section

theorem groundPrefactor_error (A p E lam η σ : ℝ)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hη : 1-A ≤ η) (hσ : 1-p ≤ σ) (hlam : 0 ≤ lam) :
    |Real.exp lam * (A*p+E)-1| ≤
      Real.exp lam - 1 + Real.exp lam * (η+σ+|E|) := by
  have hAp0 : 0 ≤ A*p := mul_nonneg hA0 hp0
  have hAp1 : A*p ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left hp1 hA0).trans (by simpa using hA1)
  have hloss : 1-A*p ≤ η+σ := by
    have hh := mul_le_mul_of_nonneg_right hA1 (sub_nonneg.mpr hp1)
    nlinarith
  have hlog := Real.exp_pos lam
  have hex : 1 ≤ Real.exp lam := Real.one_le_exp hlam
  have hsplit : Real.exp lam * (A*p+E)-1 =
      (Real.exp lam - 1) + Real.exp lam * ((A*p-1)+E) := by ring
  rw [hsplit]
  calc
    |Real.exp lam - 1 + Real.exp lam * (A*p-1+E)| ≤
        |Real.exp lam - 1| + |Real.exp lam * (A*p-1+E)| := abs_add_le _ _
    _ ≤ Real.exp lam - 1 + Real.exp lam * (η+σ+|E|) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hex), abs_mul, abs_of_pos hlog]
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ hlog.le
      exact (abs_add_le _ _).trans (by
        rw [abs_of_nonpos (sub_nonpos.mpr hAp1)]
        linarith)

theorem normalized_groundPrefactor (V m lam g variance p e σ : ℝ)
    (hV : 0 < V) (hg : 0 < g) (hvar : 0 ≤ variance)
    (hnorm : V*m^2+variance=1) (hgap : g*variance≤lam)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hσ : 1-p ≤ σ) :
    |V*m*(Real.exp lam*(m*p+e))-1| ≤
      Real.exp lam-1 + Real.exp lam*(lam/g+σ+|V*m*e|) := by
  have hlam : 0 ≤ lam := (mul_nonneg hg.le hvar).trans hgap
  have hη : 1-V*m^2 ≤ lam/g := by
    apply (le_div_iff₀ hg).mpr
    rw [show 1-V*m^2=variance by linarith]
    simpa [mul_comm] using hgap
  have hb := groundPrefactor_error (V*m^2) p (V*m*e) lam (lam/g) σ
    (mul_nonneg hV.le (sq_nonneg m)) (by linarith) hp0 hp1 hη hσ hlam
  have hident : V*m*(Real.exp lam*(m*p+e)) = Real.exp lam*(V*m^2*p+V*m*e) := by ring
  rw [hident]
  exact hb

#print axioms groundPrefactor_error
#print axioms normalized_groundPrefactor
end
end KiwiLean.S0003
