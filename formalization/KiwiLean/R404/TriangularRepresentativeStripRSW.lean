
import KiwiLean.R404.TriangularFixedCircuitStripRSW
import KiwiLean.R404.TriangularRepresentativeAttachment

/-! The same ordinary three-strip tests also discharge the separately
prepared rectangle-representative input. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set Real MeasureTheory
open scoped ENNReal Classical
noncomputable section

theorem preparedRSW_of_reservoirTests {s t : ℕ} (r : RectangleCrossing s)
    (ht : 0<t) (hlarge : 480*t≤s) (C : StripColumns s t) (p : Set.Icc (0:ℝ) 1)
    {c₁ c₂ c₃ : ℝ} (H : ∀ i : Fin C.size,
      let W := r.prepareStrip ht hlarge C i
      ReservoirTrialLower p t (stripColumn t (C.index i)) W.peak (gridCenter t W.grid.val) c₁ c₂ c₃) :
    r.PreparedRSW ht hlarge C p c₁ c₂ c₃ :=
  ⟨fun i => (H i).1,fun i => (H i).2.1,fun i => (H i).2.2⟩

theorem exists_preparedRSW_of_armWindow {Λ K B A : ℝ} (Λ0 : 0≤Λ) (K1 : 1≤K)
    (B0 : 0<B) (A0 : 0<A) :
    ∃ c₁ c₂ c₃ R₀ : ℝ, 0<c₁ ∧ 0<c₂ ∧ 0<c₃ ∧ 0<R₀ ∧ ∀ {R : ℝ}, R₀≤R →
      ∀ {p : Set.Icc (0:ℝ) 1}, |(p:ℝ)-1/2| ≤ Λ*R^(-(3/4:ℝ)) →
      (∀ u : Set.Icc (0:ℝ) 1, (u:ℝ)∈betweenCritical p → RectArmPower u ⌊B*R⌋₊ K) →
      ∀ {s t : ℕ}, 20≤t → (t:ℝ)≤A*R → ∀ (ht : 0<t) (hlarge : 480*t≤s)
      (r : RectangleCrossing s) (C : StripColumns s t),
      r.PreparedRSW ht hlarge C p c₁ c₂ c₃ := by
  obtain ⟨c₁,c₂,c₃,R₀,h₁,h₂,h₃,h₀,H⟩ := exists_reservoirTests_of_armWindow Λ0 K1 B0 A0
  refine ⟨c₁,c₂,c₃,R₀,h₁,h₂,h₃,h₀,?_⟩
  intro R hR p near arms s t ht20 tR ht hlarge r C
  apply preparedRSW_of_reservoirTests r ht hlarge C p
  intro i
  let W := r.prepareStrip ht hlarge C i
  exact H hR near arms ht20 tR _ W.peak (gridCenter t W.grid.val) W.peak_column W.center_near

#print axioms exists_preparedRSW_of_armWindow

end
end KiwiLean.R404.Triangular.RectPivotal

