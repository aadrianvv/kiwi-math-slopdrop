import KiwiLean.R404.Dec23FiniteBias
import KiwiLean.R404.TriangularCylinderCalculus

/-! Exact reflected-bias product inequality for any measurable observable depending on
a specified finite set in the *infinite* triangular-lattice product law. -/
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory FiniteBias
open scoped ENNReal Classical
noncomputable section

theorem cylinder_tilt {S : Finset Site} {E : Set Config} (localE : EventReads S E) (p : Icc (0:ℝ) 1) :
    (4*(p:ℝ)*(1-(p:ℝ)))^S.card * ((siteLaw half).real E)^2 ≤
      (siteLaw p).real E * (siteLaw (unitInterval.symm p)).real E := by
  rw [siteLaw_real_eq_finiteColorLaw localE half,siteLaw_real_eq_finiteColorLaw localE p,
    siteLaw_real_eq_finiteColorLaw localE (unitInterval.symm p)]
  simpa only [Fintype.card_coe] using finite_event_tilt p ((extendSites S) ⁻¹' E)

theorem cylinder_lower_of_area {S : Finset Site} {E : Set Config} (localE : EventReads S E)
    (p : Icc (0:ℝ) 1) (room : 8*(S.card:ℝ)*((p:ℝ)-1/2)^2≤1) :
    ((siteLaw half).real E)^2/2 ≤ (siteLaw p).real E := by
  have B := window_factor S.card p.2.1 p.2.2 room
  have C := (cylinder_tilt localE p).trans
    (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one)
  calc
    _ = (1/2)*((siteLaw half).real E)^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right B (sq_nonneg _)).trans C

/-- An explicit scale-free subwindow, using the true number of relevant coordinates, not
an ambient lattice cutoff. For N≤(12(l+1))², bias 1/(100(l+1)) already suffices. -/
theorem square_area_budget {N l : ℕ} (card : N≤(12*(l+1))^2) {p : ℝ}
    (small : |p-1/2| *((l:ℝ)+1)≤1/100) : 8*(N:ℝ)*(p-1/2)^2≤1 := by
  have hN : (N:ℝ)≤(12*((l:ℝ)+1))^2 := by exact_mod_cast card
  have prod0 : 0≤|p-1/2| *((l:ℝ)+1) := by positivity
  have hsq := pow_le_pow_left₀ prod0 small 2
  rw [mul_pow,sq_abs] at hsq
  calc 8*(N:ℝ)*(p-1/2)^2 ≤ 8*(12*((l:ℝ)+1))^2*(p-1/2)^2 :=
           mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)
       _ = 1152*((p-1/2)^2*((l:ℝ)+1)^2) := by ring
       _ ≤ 1152*((1/100:ℝ)^2) := by gcongr
       _ ≤ 1 := by norm_num

#print axioms cylinder_tilt
#print axioms cylinder_lower_of_area
#print axioms square_area_budget
end
end KiwiLean.R404.Triangular.RecordCross
