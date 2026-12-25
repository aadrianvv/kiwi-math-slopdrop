import KiwiLean.R007.WholeSeamBill
import KiwiLean.R007.RetainedWholePhysicalLaw
/-! Genuine continuum excursion with the same logarithmic reference
that drives the Gibbs sampler and is retained under the wall. It suffices
to monitor countably many queries; this also handles endpoints at k=m+1. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.BlockApprox
open scoped ENNReal NNReal Topology

theorem measurable_queried_interpolation {Ω κ:Type*}[MeasurableSpace Ω][Countable κ]
    (m:ℕ)(η w:ℝ)(U:ℝ→Ω→ℝ)(mes:∀y,Measurable (U y))(query:κ→ℝ):
    MeasurableSet (queriedInterpolationBad m η w U (Set.range query)):=by
  let E:=fun k:ℕ=>fun j:κ=>{z:Ω | (1≤k ∧ k≤m ∧ query j∈Icc (k:ℝ) ((k:ℝ)+1)) ∧
       sqrt (query j)*w*exp (-η*endDepth (log ((m:ℝ)+1)) (log (query j))) <
       abs (sqrt (query j)*U (query j) z-
        ((((k:ℝ)+1-query j)*sqrt (k:ℝ))*U (k:ℝ) z+
         ((query j-k)*sqrt ((k:ℝ)+1))*U ((k:ℝ)+1) z))}
  have eq:queriedInterpolationBad m η w U (Set.range query)=⋃k,⋃j,E k j:=by
    ext z;constructor
    · rintro ⟨k,kp,km,y,r,⟨j,rfl⟩,h⟩
      exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨j,⟨kp,km,r⟩,h⟩⟩
    · intro h
      obtain ⟨k,K⟩:=mem_iUnion.mp h
      obtain ⟨j,⟨kp,km,r⟩,h⟩:=mem_iUnion.mp K
      exact ⟨k,kp,km,query j,r,⟨j,rfl⟩,h⟩
  rw [eq]
  apply MeasurableSet.iUnion;intro k
  apply MeasurableSet.iUnion;intro j
  by_cases h : 1≤k ∧ k≤m ∧ query j∈Icc (k:ℝ) ((k:ℝ)+1)
  · simp only [E,h,true_and]
    apply measurableSet_lt measurable_const
    have H (a:ℝ):Measurable (U a):=mes a
    fun_prop
  · have ee : E k j = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ hz => h hz.1)
    rw [ee]
    exact MeasurableSet.empty

theorem logarithmic_queried_seam_bill {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (b:ℝ)(p:ℕ)(bp:0<b)(b1:b<1)(bs:b^2=(2:ℝ)^(-(1:ℝ)))(bpw:2*b^(2*p)<1)(pp:1<p):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(_time:1≤log ((m:ℝ)+1)) {ι ι':Type}[Countable ι][Countable ι']
      (t h:ι→ℝ)(_times:∀i,t i∈Icc 0 (log ((m:ℝ)+1)))(_levels:∀i,0≤h i)
      (query:ι'→ℝ){η w:ℝ},0≤η→η≤1/2→0<w→
    let T:=log ((m:ℝ)+1)
    let A:={z|∀i,J (interior T (t i)) z≤h i}
    let U:=fun y z=>J (interior T (log y)) z
    (P.restrict A).real (queriedInterpolationBad m η w U (Set.range query))≤P.real A*C/w^p:=by
  obtain ⟨C,c0,S⟩:=physical_queried_seam_bill law b p bp b1 bs bpw pp
  refine ⟨C,c0,?_⟩;intro m time ι ι' _ _ t h times levels query η w ep eh wp T A U
  let Y:=fun (y:ℝ)(z:(ℕ⊕ℝ)→ℝ)=>z (.inr (log y))
  have M:=measurable_queried_interpolation m η w Y (fun y=>measurable_pi_apply _) query
  have ⟨R,H⟩:=retained_joint_physical_log law law T t h _ M
  change (P.restrict _).real (queriedInterpolationBad m η w (fun y z=>J (physicalLoad T (log y)) z) (range query))=
         (P.restrict A).real (queriedInterpolationBad m η w U (range query)) at H
  rw [←H,←R]
  exact S time t h times levels query ep eh wp
#print axioms logarithmic_queried_seam_bill
end KiwiLean.R007.Gaussian
