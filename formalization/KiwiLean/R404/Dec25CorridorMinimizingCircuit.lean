import KiwiLean.R404.Dec25CorridorCanonicalDomain

/-! If the enclosing boundary is selected by *setwise Hausdorff*
minimization, its required approximation is not a new convergence
axiom: comparison with the actual raw digitization gives it. This
criterion deliberately does not identify Hausdorff and path metrics. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Corridor Set Metric Filter
open scoped ENNReal Topology

theorem minimizing_circuit_enclosure {I:Type*}[Finite I](a b:I→ℝ×ℝ)(c:ℝ×ℝ)
    (core:∀i,aboutKernel c (a i) (b i))(R:ℕ→ℝ)(rp:∀n,0<R n)(large:Tendsto R atTop atTop)
    (D:ℕ→Set Site)(fd:∀n,(D n).Finite)
    (encl:∀ᶠ n in atTop,axialAt (R n) ⁻¹' rectUnion a b⊆D n)
    (best:let U:=nativeAxes ⁻¹' rectUnion a b
          ∀ᶠ n in atTop,hausdorffEDist (domainDual (D n) (R n)) (frontier U)≤
              hausdorffEDist (dualBoundary U (R n)) (frontier U))
    {τ:ℝ}(tp:0<τ) :
    ∀ᶠ n in atTop,axialAt (R n) ⁻¹' rectUnion a b⊆D n ∧
        D n⊆axialAt (R n) ⁻¹' aboutUnion c a b (1+τ) := by
  apply canonical_domain_sandwich a b c core R rp large D fd encl _ tp
  intro ε pos
  let U:=nativeAxes ⁻¹' rectUnion a b
  have sm:0<ε/2:=by positivity
  filter_upwards [best,dual_boundary_eventually a b c core R rp large sm] with n mn comp
  have ed:hausdorffEDist (dualBoundary U (R n)) (frontier U)≤ENNReal.ofReal (ε/2):=by
    apply hausdorffEDist_le_of_mem_edist
    · intro w hw
      obtain ⟨z,hz,d⟩:=comp.1 w hw
      exact ⟨z,hz,(edist_lt_ofReal.mpr d).le⟩
    · intro z hz
      obtain ⟨w,hw,d⟩:=comp.2 z hz
      exact ⟨w,hw,(edist_lt_ofReal.mpr d).le⟩
  have close:hausdorffEDist (domainDual (D n) (R n)) (frontier U)<ENNReal.ofReal ε:=
    (mn.trans ed).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg sm.le).mpr (by linarith))
  intro w hw
  obtain ⟨z,hz,d⟩:=exists_edist_lt_of_hausdorffEDist_lt hw close
  exact ⟨z,hz,edist_lt_ofReal.mp d⟩

#print axioms minimizing_circuit_enclosure
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
