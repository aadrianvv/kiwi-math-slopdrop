import KiwiLean.R033.IIDSmallEndRate
/-! Genuine random-background version: integrating all coefficients not
among the marked even sites costs no additional factor. The continuum
event is Borel by compact projection, not by an uncountable union. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal
theorem iid_background_rate (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (nc:∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c)):
    ∃a C:ℝ,0<a ∧ 0<C ∧ ∀(N:ℕ),0<N→∀{β:Type} [Fintype β] (M:Measure (β→ℝ)) [IsProbabilityMeasure M]
    (B:(β→ℝ)×ℝ→ℝ),Continuous B→∀(I:Set ℝ),IsCompact I→∀{d δ:ℝ},0≤d→d≤1→
    (∀x∈I,d≤|x|)→0≤δ→2*δ<a*d^(2*N)→
    (M.prod (Measure.pi (fun _:Fin N=>ν))).real {w|w.2∈nearCoefficients N (fun x=>B (w.1,x)) I δ}≤ C/√(N:ℝ):=by
  obtain ⟨a,C,ha,hC,D⟩:=iid_small_end_inverse_sqrt ν nc
  refine ⟨a,C,ha,hC,?_⟩
  intro N hN β _ M _ B hB I hI d δ hd d1 sep ep gap
  let V:=Measure.pi (fun _:Fin N=>ν)
  let H:Set ((β→ℝ)×(Fin N→ℝ)):={w|w.2∈nearCoefficients N (fun x=>B (w.1,x)) I δ}
  let :CompactSpace I:=isCompact_iff_compactSpace.mp hI
  let P:=fun z:((β→ℝ)×(Fin N→ℝ))×I=>evenPoly N (fun x=>B (z.1.1,x)) z.1.2 z.2
  have CP:Continuous P:=by unfold P evenPoly;fun_prop
  have LE:IsClosed (⋂x:I,{w:(β→ℝ)×(Fin N→ℝ)|-δ≤P (w,x)}):=by
    apply isClosed_iInter;intro x
    exact isClosed_le continuous_const (CP.comp (continuous_id.prodMk continuous_const))
  have RI:=isClosedMap_fst_of_compactSpace _ (isClosed_le CP continuous_const (g:=fun _=>δ))
  have EQ:H=(⋂x:I,{w:(β→ℝ)×(Fin N→ℝ)|-δ≤P (w,x)})∩(Prod.fst '' {z|P z≤δ}):=by
    ext z;simp [H,nearCoefficients,P]
  have meas:MeasurableSet H:=by rw [EQ];exact (LE.inter RI).measurableSet
  have cq:0≤C/√(N:ℝ):=div_nonneg hC.le (sqrt_nonneg _)
  have point (w:β→ℝ):V (Prod.mk w ⁻¹' H)≤ENNReal.ofReal (C/√(N:ℝ)):=by
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal cq]
    exact D N hN _ (hB.comp (continuous_const.prodMk continuous_id)) I hI hd d1 sep ep gap
  have tot:(M.prod V) H≤ENNReal.ofReal (C/√(N:ℝ)):=by
    rw [Measure.prod_apply meas];exact (lintegral_mono point).trans_eq (by simp)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top tot).trans_eq (ENNReal.toReal_ofReal cq)
#print axioms iid_background_rate
end KiwiLean.R033
