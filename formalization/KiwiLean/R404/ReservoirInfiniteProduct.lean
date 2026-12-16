import KiwiLean.R404.ReservoirExterior
import Mathlib.Probability.ProductMeasure

/-! Exterior regrouping for the full countable (indeed arbitrary)
site-product space. The distinguished block is the possibly infinite
exterior, and the finitely many remaining blocks are the withheld sites.
No truncation of the exterior law is needed in the terminal-shell case. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal ProbabilityTheory

namespace KiwiLean.R404

section InfiniteProduct

variable {Λ K A : Type*} [Fintype K] [MeasurableSpace A] {J : Option K → Type*}
    (ν : Λ → Measure A) [∀ x, IsProbabilityMeasure (ν x)]

/-- Actual coordinate projection regrouping an exterior and the hidden blocks.
The indexing equivalence accounts for every site exactly once. -/
def infiniteSiteDissection (e : (Σ i, J i) ≃ Λ) :
    (Λ → A) → (J none → A) × ((i : K) → J (some i) → A) :=
  fun ω => (fun j => ω (e ⟨none,j⟩), fun i j => ω (e ⟨some i,j⟩))

/-- The projective-limit product law splits as the entire exterior law
times the finite family product of original hidden-block laws. -/
theorem measurePreserving_infiniteSiteDissection (e : (Σ i, J i) ≃ Λ) :
    MeasurePreserving (infiniteSiteDissection e) (Measure.infinitePi ν)
      ((Measure.infinitePi fun j : J none => ν (e ⟨none,j⟩)).prod
        (Measure.pi fun i => Measure.infinitePi fun j : J (some i) => ν (e ⟨some i,j⟩))) := by
  let μ₁ (x : Σ i, J i) := ν (e x)
  let μ₂ (i : Option K) := Measure.infinitePi (fun j : J i => ν (e ⟨i,j⟩))
  let f₁ := MeasurableEquiv.piCongrLeft (fun _ : Σ i, J i => A) e.symm
  let f₂ := MeasurableEquiv.piCurry (fun (_i : Option K) (_j : J _i) => A)
  let f₃ := MeasurableEquiv.piOptionEquivProd (fun i : Option K => J i → A)
  have h₁ : MeasurePreserving f₁ (Measure.infinitePi ν) (Measure.infinitePi μ₁) := by
    refine ⟨f₁.measurable, ?_⟩
    simpa only [f₁, μ₁, Equiv.apply_symm_apply] using
      Measure.infinitePi_map_piCongrLeft (fun x : Σ i, J i => ν (e x)) e.symm
  have h₂ : MeasurePreserving f₂ (Measure.infinitePi μ₁) (Measure.pi μ₂) := by
    refine ⟨f₂.measurable, ?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_piCurry (fun i j => ν (e ⟨i,j⟩))
  have h₃ : MeasurePreserving f₃ (Measure.pi μ₂) ((Measure.pi fun i => μ₂ (some i)).prod (μ₂ none)) :=
    MeasurePreserving.symm f₃.symm ⟨f₃.symm.measurable, Measure.pi_map_piOptionEquivProd μ₂⟩
  have hswap : MeasurePreserving Prod.swap ((Measure.pi fun i => μ₂ (some i)).prod (μ₂ none))
      ((μ₂ none).prod (Measure.pi fun i => μ₂ (some i))) := Measure.measurePreserving_swap
  have h := hswap.comp (h₃.comp (h₂.comp h₁))
  change MeasurePreserving (infiniteSiteDissection e) (Measure.infinitePi ν)
    ((μ₂ none).prod (Measure.pi (fun i => μ₂ (some i))))
  have he : infiniteSiteDissection e = Prod.swap ∘ (f₃ ∘ (f₂ ∘ f₁)) := by
    funext ω
    have hc (i : Option K) (j : J i) : f₂ (f₁ ω) i j = ω (e ⟨i,j⟩) := by
      change f₁ ω ⟨i,j⟩ = _
      dsimp only [f₁]
      rw [MeasurableEquiv.coe_piCongrLeft]
      simpa only [e.symm_apply_apply] using
        Equiv.piCongrLeft_apply_apply (P := fun _ => A) (e := e.symm) ω (e ⟨i,j⟩)
    apply Prod.ext
    · funext j
      exact (hc none j).symm
    · funext i j
      exact (hc (some i) j).symm
  rw [he]
  exact h

/-- Under any measurable event in the full exterior, the entire hidden
product law is unchanged. No finite-exterior event hypothesis appears. -/
theorem infiniteSite_hidden_product_law (e : (Σ i, J i) ≃ Λ) {T : Set (J none → A)}
    (hT : MeasurableSet T)
    (hpos : (Measure.infinitePi fun j : J none => ν (e ⟨none,j⟩)) T ≠ 0) :
    MeasurePreserving (fun ω : Λ → A => (infiniteSiteDissection e ω).2)
      (Measure.infinitePi ν)[|(infiniteSiteDissection e) ⁻¹' (T ×ˢ univ)]
      (Measure.pi fun i => Measure.infinitePi fun j : J (some i) => ν (e ⟨some i,j⟩)) :=
  hidden_product_law (measurePreserving_infiniteSiteDissection ν e) hT hpos

/-- Unseen block statistics are independent under the full, potentially
infinite, exterior-only conditioning. -/
theorem infiniteSite_hidden_independent (e : (Σ i, J i) ≃ Λ) {T : Set (J none → A)}
    (hT : MeasurableSet T)
    (hpos : (Measure.infinitePi fun j : J none => ν (e ⟨none,j⟩)) T ≠ 0)
    {X : (i : K) → (J (some i) → A) → ℕ} (hX : ∀ i, Measurable (X i)) :
    iIndepFun (fun i ω => X i (fun j => ω (e ⟨some i,j⟩)))
      (Measure.infinitePi ν)[|(infiniteSiteDissection e) ⁻¹' (T ×ˢ univ)] :=
  hidden_iIndepFun (measurePreserving_infiniteSiteDissection ν e) hT hpos hX

end InfiniteProduct

#print axioms measurePreserving_infiniteSiteDissection
#print axioms infiniteSite_hidden_product_law
#print axioms infiniteSite_hidden_independent

end KiwiLean.R404
