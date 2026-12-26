import KiwiLean.S0003.DeterministicOccupation

/-! A short-stay estimate from deterministic-time conditional
second moments. Only past events involving a finite scan are used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Rayleigh

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

lemma short_stay {r : ℝ} (rp : 0 < r) {E Y : Set Ω} (m : MeasurableSet E)
    {f : Ω → ℝ} (hn : ∀ ω, 0 ≤ f ω) (hi : IntegrableOn f E μ)
    (ht : ∀ ω ∈ E, ω ∉ Y → r^2 ≤ f ω)
    (small : ∫ ω in E, f ω ∂μ ≤ r^2 * (μ.real E/2)) :
    μ.real E/2 ≤ μ.real (E ∩ Y) := by
  have B := (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall hn) hi (r^2)).trans small
  rw [measureReal_restrict_apply' m] at B
  have T := le_of_mul_le_mul_left B (pow_pos rp 2)
  have S : E ⊆ (E ∩ Y) ∪ ({ω | r^2 ≤ f ω} ∩ E) := by
    intro ω e
    by_cases q : ω ∈ Y
    · exact Or.inl ⟨e,q⟩
    exact Or.inr ⟨ht ω e q,e⟩
  have M := (measureReal_mono (μ := μ) S).trans (measureReal_union_le _ _)
  linarith

variable {M : Type*} [PseudoMetricSpace M]

def visit (X : ℝ → Ω → M) (z : M) (r t : ℝ) :=
  {ω | dist (X t ω) z < r}

lemma visit_stay {X : ℝ → Ω → M} {z : M} {r c H q t : ℝ}
    (rp : 0 < r) (hn : 0 ≤ H) (ch : H*c ≤ 1/2)
    (tq : t ≤ q+c*r^2) {s : Finset ℝ}
    (m : ∀ p, MeasurableSet (visit X z (2*r) p))
    (I : IntegrableOn (fun ω => dist (X t ω) (X q ω)^2) (early (visit X z (2*r)) s q) μ)
    (B : ∫ ω in early (visit X z (2*r)) s q, dist (X t ω) (X q ω)^2 ∂μ ≤
      H * (t-q) * μ.real (early (visit X z (2*r)) s q)) :
    μ.real (early (visit X z (2*r)) s q)/2 ≤
      μ.real (early (visit X z (2*r)) s q ∩ visit X z (3*r) t) := by
  have mE : MeasurableSet (early (visit X z (2*r)) s q) := (m q).diff
    (MeasurableSet.biUnion (s.filter (· < q)).countable_toSet fun p _ => m p)
  apply short_stay rp mE (fun _ => sq_nonneg _) I
  · intro ω e h
    change ¬dist (X t ω) z < 3*r at h
    have d : dist (X q ω) z < 2*r := e.1
    exact pow_le_pow_left₀ rp.le (by linarith [dist_triangle (X t ω) (X q ω) z]) 2
  have W := mul_le_mul_of_nonneg_left (show t-q ≤ c*r^2 by linarith) hn
  have D : H * (t-q) ≤ r^2 / 2 := by
    linarith [mul_le_mul_of_nonneg_right ch (sq_nonneg r)]
  exact B.trans ((mul_le_mul_of_nonneg_right D measureReal_nonneg).trans (le_of_eq (by ring)))

end Rayleigh
end KiwiLean.S0003
