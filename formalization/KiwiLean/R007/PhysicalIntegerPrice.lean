import KiwiLean.R007.WholeQuadraturePrice
import KiwiLean.R007.WholeThermalPrice
import KiwiLean.R007.PhysicalIntegerLedger
import KiwiLean.R007.RetainedWholePhysicalLaw
/-! Change the full variance-matched thermal Gaussian integer readout to
the literal continuum survival process on its own logarithmic white sheet.
The price is relative to that sheet's true survival and is uniform in
the horizon, the grid, and the number of partition cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal Topology

def packetStep {m:ℕ}(σ:ℕ→ℝ)(z:ℕ→ℝ)(k:ℕ):ℝ:=
  ∑b:PacketIndex m,∑i:Fin (packetCount b),rowWeight k (packetStart b) i.val*
     (σ (packetStart b+i.val)*z (packetStart b+i.val))

def gridCutAllowance (m:ℕ)(r w:ℝ)(k:ℕ):ℝ:=sqrt 2*w*
      r^(packetDepth (Nat.log 2 m) (Nat.log 2 (min k m)))*(2/(1-(1/sqrt 2)/r))

def thermalCutBad (m:ℕ)(r w:ℝ)(σ:ℕ→ℝ):Set ((ℕ⊕ℝ)→ℝ):=
  {z|∃k:ℕ,0<k ∧ k≤m+1 ∧ 2*gridCutAllowance m r w k <
    abs (@packetStep m σ (fun i=>z (.inl i)) k-sqrt (2*(k:ℝ))*z (.inr (log k)))/sqrt k}

theorem measurable_thermalCutBad (m:ℕ)(r w:ℝ)(σ:ℕ→ℝ):MeasurableSet (thermalCutBad m r w σ):=by
  simp only [thermalCutBad,ofPred_exists]
  apply MeasurableSet.iUnion;intro k
  apply MeasurableSet.const_and;apply MeasurableSet.const_and
  apply measurableSet_lt measurable_const
  unfold packetStep;fun_prop

theorem physical_integer_grid_price {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {I:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) P)
    {g r:ℝ}(ag:1/sqrt 2≤g)(gr:g<r)(r1:r≤1)(p:ℕ)(pp:0<p):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(hm:0<m)(_T₁:1≤log ((m:ℝ)+1))(σ:ℕ→ℝ)
      (_amp:∀(b:PacketIndex m) i,i∈range (packetCount b)→
        abs (σ (packetStart b+i)-1)≤4*(packetStart b:ℝ)/m+4/sqrt (packetStart b:ℝ))
      {ι:Type}[Countable ι](t h:ι→ℝ)(_times:∀i,t i∈Icc 0 (log ((m:ℝ)+1)))(_levels:∀i,0≤h i)
      {w:ℝ},0<w→
    let T:=log ((m:ℝ)+1)
    let X:=fun (z:Ω)(j:ℕ⊕ℝ)=>I (Sum.elim unitCellLoad (physicalLoad T) j) z
    let A:={z|∀i,I (physicalLoad T (t i)) z≤h i}
    (P.restrict A).real (X ⁻¹' thermalCutBad m r w σ)≤P.real A*C/w^p:=by
  obtain ⟨C,c0,S⟩:=whole_thermal_curve_price law ag gr r1 p pp
  obtain ⟨B,b0,W⟩:=whole_thermal_quadrature_price law ag gr r1 p pp
  refine ⟨C+B,add_nonneg c0 b0,?_⟩
  intro m hm time σ amp ι _ t h times levels w wp T X A
  let f:=fun (b:PacketIndex m)(k:ℕ)(z:Ω)=>thresholdCurve (packetStart b) (fun i=>σ (packetStart b+i)-1)
         (fun i:Fin (packetCount b)=>I (unitCellLoad (packetStart b+i.val)) z) k
  let F:=fun (z:Ω)(k:ℕ)=>∑b:PacketIndex m,f b k z
  let G:=fun (z:Ω)(k:ℕ)=>∑b:PacketIndex m,cellQuadError I hm b k z
  let E:=fun (H:Ω→ℕ→ℝ)=>{z|∃k:ℕ,0<k ∧ k≤m+1 ∧ gridCutAllowance m r w k<abs (H z k)/sqrt k}
  have fe:(P.restrict A).real (E F)≤P.real A*C/w^p:=S hm time (fun i=>σ i-1) amp t h times levels wp
  have ge:(P.restrict A).real (E G)≤P.real A*B/w^p:=W hm time t h times levels wp
  have sub:X ⁻¹' thermalCutBad m r w σ≤ᵐ[P.restrict A] E F∪E G:=by
    filter_upwards [ae_restrict_of_ae (physical_normalized_integer_ledger I hm σ)] with z hz
    rintro ⟨k,kp,km,fail⟩
    change 2*gridCutAllowance m r w k <
      abs (@packetStep m σ (fun i=>I (unitCellLoad i) z) k-sqrt (2*(k:ℝ))*I (physicalLoad T (log k)) z)/sqrt k at fail
    have H:@packetStep m σ (fun i=>I (unitCellLoad i) z) k-sqrt (2*(k:ℝ))*I (physicalLoad T (log k)) z=F z k+G z k:=hz k kp
    rw [H] at fail
    by_cases ex:gridCutAllowance m r w k<abs (F z k)/sqrt k
    · exact Or.inl ⟨k,kp,km,ex⟩
    · refine Or.inr ⟨k,kp,km,?_⟩
      have U:=div_le_div_of_nonneg_right (abs_add_le (F z k) (G z k)) (sqrt_nonneg (k:ℝ))
      rw [add_div] at U
      linarith only [fail,U,not_lt.mp ex]
  exact ((ENNReal.toReal_mono (measure_ne_top (P.restrict A) _) (measure_mono_ae sub)).trans
    ((measureReal_union_le (E F) (E G)).trans (add_le_add fe ge))).trans_eq (by ring)
#print axioms physical_integer_grid_price
end KiwiLean.R007.Gaussian
