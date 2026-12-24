import KiwiLean.S0005.ConeTail
import KiwiLean.S0005.ConeInitial
import KiwiLean.S0005.EndCompact

/-! # A Borel endpoint decoder on the compact trace space -/
noncomputable section
namespace KiwiLean.S0005.Ends
open MeasureTheory Set
set_option autoImplicit false

theorem trace_endpoint {ν : Measure PathSpace} [IsProbabilityMeasure ν]
    (h : Brownian ν readPath) :
    ∃ D : Trace → ℂ, @Measurable _ _ (borel Trace) _ D ∧
      ∀ᵐ w ∂ν, D (imagePath w) = w 1 := by
  obtain ⟨K,hk,hw⟩ := Cut.wedged_initial h.reverse
  have good : ∀ᵐ w ∂ν, w 0 = 0 ∧ ConeTail K w ∧ NoPocket K w := by
    filter_upwards [h.start,hw,no_pocket h hk] with w z a b
    exact ⟨by simpa [readPath] using z,cone_tail a,b⟩
  obtain ⟨L,c,ok,s⟩ := compact_cover_of good
  have unique (w : PathSpace) (m1 : w ∈ ⋃ i,L i) (v : PathSpace) (m2 : v ∈ ⋃ i,L i)
      (eq : range w = range v) :=
    cone_unique (ok w m1).2.1 (ok v m2).2.2 ((ok w m1).1.trans (ok v m2).1.symm) eq
  obtain ⟨D,m,r⟩ := inverse_on c unique
  exact ⟨D,m,s.mono r⟩

#print axioms trace_endpoint
end KiwiLean.S0005.Ends
