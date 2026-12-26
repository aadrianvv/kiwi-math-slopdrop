import KiwiLean.R033.DoubleCapBound
import KiwiLean.R033.ReverseOuterTail
import KiwiLean.R033.ExteriorEnvelopeTail

/-! Growing both caps by one costs only the two height tails and the two free-path tails. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

def cappedMass (F : FBM.{0} (1/2)) (G : PathLaw stationary) (l : ℝ) (K : ℕ) (u : ℝ) :=
  (doubleMeasure F G K).real (doublePass F G l K ∩ doubleCap F G l K (joinWidth u))

theorem double_shell (F : FBM.{0} (1/2)) (G : PathLaw stationary) {r : ℝ} (rp : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {l : ℝ} {K : ℕ}, l ≤ reverseClock 0 1 → reverseClock 0 K ≤ l →
      ∀ u : ℝ, 0 ≤ u → cappedMass F G l K (u+1) ≤ cappedMass F G l K u +
        B * exp (-(r*u)) * (exteriorPrice F l K (exteriorCap (joinWidth (u+1))))^2 := by
  obtain ⟨C,cp,price⟩ := reverse_outer_tail F rp
  obtain ⟨L,lp,left⟩ := exteriorEnvelope_tail F G rp
  obtain ⟨R,rn,right⟩ := exteriorEnvelope_tail F (reflectStationary G) rp
  refine ⟨2*C+L+R,by positivity,?_⟩
  intro l K wide cover u up
  let W := reverseWindowMeasure F K
  let A := reverseWindowEvent F l 0 K (exteriorCap (joinWidth (u+1)))
  let H := A ∩ {z | u < reverseWindowHeight F l 0 K 0 z}
  let U := (exteriorEnvelope G u)ᶜ
  let V : Set G.Ω := (exteriorEnvelope (reflectStationary G) u)ᶜ
  let P := doublePass F G l K
  let Q := P ∩ doubleCap F G l K (joinWidth u)
  let X := (H ×ˢ A) ×ˢ (univ : Set G.Ω)
  let Y := (A ×ˢ H) ×ˢ (univ : Set G.Ω)
  let Z := (A ×ˢ A) ×ˢ (U ∪ V)
  have incl : P ∩ doubleCap F G l K (joinWidth (u+1)) ⊆ Q ∪ ((X ∪ Y) ∪ Z) := by
    intro z hz
    have ax : z.1.1 ∈ A := hz.2.1.1
    have ay : z.1.2 ∈ A := hz.2.1.2
    by_cases bx : reverseWindowHeight F l 0 K 0 z.1.1 ≤ u
    · by_cases by' : reverseWindowHeight F l 0 K 0 z.1.2 ≤ u
      · by_cases aux : z.2 ∈ U ∪ V
        · exact Or.inr (Or.inr ⟨⟨ax,ay⟩,aux⟩)
        exact Or.inl ⟨hz.1,double_forces_cap F G (reverseWindow_lt wide).le up hz.1 bx by'
          (Classical.byContradiction fun hn => aux (Or.inl hn)) (Classical.byContradiction fun hn => aux (Or.inr hn))⟩
      exact Or.inr (Or.inl (Or.inr ⟨⟨ax,ay,lt_of_not_ge by'⟩,mem_univ _⟩))
    exact Or.inr (Or.inl (Or.inl ⟨⟨⟨ax,lt_of_not_ge bx⟩,ay⟩,mem_univ _⟩))
  let M := doubleMeasure F G K
  have bound : M.real (P ∩ doubleCap F G l K (joinWidth (u+1))) ≤
      M.real Q + ((M.real X + M.real Y) + M.real Z) :=
    (measureReal_mono incl).trans ((measureReal_union_le ..).trans (add_le_add le_rfl
      ((measureReal_union_le ..).trans (add_le_add (measureReal_union_le ..) le_rfl))))
  refine bound.trans (add_le_add le_rfl ?_)
  have tail : W.real H ≤ C * exp (-(r*u)) * W.real A :=
    price wide cover (joinWidth_nonneg (by positivity)) u
  have aux : G.μ.real (U ∪ V) ≤ L * exp (-(r*u)) + R * exp (-(r*u)) :=
    (measureReal_union_le ..).trans (add_le_add (left u up) (right u up))
  simp only [X,Y,Z,M,doubleMeasure,measureReal_prod_prod,probReal_univ,mul_one]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right tail measureReal_nonneg)
    (mul_le_mul_of_nonneg_left tail measureReal_nonneg))
    (mul_le_mul_of_nonneg_left aux (mul_nonneg measureReal_nonneg measureReal_nonneg))).trans_eq ?_
  change _ = _ * (W.real A)^2
  unfold W
  ring

#print axioms double_shell
end KiwiLean.R033
