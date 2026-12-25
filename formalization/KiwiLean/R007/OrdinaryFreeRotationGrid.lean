import KiwiLean.R007.LogarithmicTransferPrice
/-! An auxiliary Gaussian rotation sheet costs no positivity or
conditional-independence assumption. Subtract the same continuum readout
from the thermal grids with profiles 1+b and 1 on that UNRETAINED sheet.
Its two exceptional sets cost ordinary probability, so an independent
retained first sheet pays their price times its exact surviving mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.BlockApprox
open KiwiLean.R007.Switch.Low
open scoped ENNReal NNReal Topology

theorem packetStep_free_difference (m:ℕ)(v:ℕ→ℝ)(z:ℕ→ℝ)(k:ℕ):
    @packetStep m (fun i=>1+v i) z k-@packetStep m (fun _=>1) z k=@packetStep m v z k:=by
  simp only [packetStep,←sum_sub_distrib]
  apply sum_congr rfl;intro b _
  apply sum_congr rfl;intro i _
  ring

theorem unretained_free_rotation_price {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {g r:ℝ}(ag:1/sqrt 2≤g)(gr:g<r)(r1:r≤1)(p:ℕ)(pp:0<p):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(_hm:0<m)(_T1:1≤log ((m:ℝ)+1))(v:ℕ→ℝ)
      (_amp:∀(b:PacketIndex m) i,i∈range (packetCount b)→
        |v (packetStart b+i)|≤4*(packetStart b:ℝ)/m+4/sqrt (packetStart b:ℝ)){w:ℝ},0<w→
      P.real {z|∃k:ℕ,0<k ∧ k≤m+1 ∧ 4*gridCutAllowance m r w k <
        abs (@packetStep m v (fun i=>J (logCell i) z) k)/sqrt k}≤C/w^p:=by
  obtain ⟨C,c0,S⟩:=logarithmic_thermal_grid_price law ag gr r1 p pp
  refine ⟨2*C,by positivity,?_⟩
  intro m hm time v amp w wp
  let T:=log ((m:ℝ)+1)
  let t:Empty→ℝ:=Empty.elim
  let A:Set Ω:={z|∀i:Empty,J (interior T (t i)) z≤t i}
  let X:=fun (z:Ω)(j:ℕ⊕ℝ)=>J (Sum.elim logCell (interior T) j) z
  let E:=fun s:ℕ→ℝ=>X ⁻¹' thermalCutBad m r w s
  have ae:A=univ:=by ext z;simp [A]
  have B(s:ℕ→ℝ)(bnd:∀(b:PacketIndex m) i,i∈range (packetCount b)→
      |s (packetStart b+i)-1|≤4*(packetStart b:ℝ)/m+4/sqrt (packetStart b:ℝ)):
      P.real (E s)≤C/w^p:=by
    have H:=S hm time s bnd t t (fun i=>nomatch i) (fun i=>nomatch i) wp
    change (P.restrict A).real (E s)≤P.real A*C/w^p at H
    simpa only [ae,Measure.restrict_univ,probReal_univ,one_mul] using H
  have L:=B (fun i=>1+v i) (by intro b i hi;simpa only [add_sub_cancel_left] using amp b i hi)
  have R:=B (fun _=>1) (by intro b i hi;simp only [sub_self,abs_zero];positivity)
  apply (measureReal_mono (s₂:=E (fun i=>1+v i)∪E (fun _=>1)) ?_ (measure_ne_top P _)).trans
  · exact ((measureReal_union_le ..).trans (add_le_add L R)).trans_eq (by ring)
  · rintro z ⟨k,kp,km,large⟩
    let value:=fun σ:ℕ→ℝ=>@packetStep m σ (fun i=>J (logCell i) z) k
    let Z:=sqrt (2*(k:ℝ))*J (interior T (log k)) z
    let B:=2*gridCutAllowance m r w k
    by_cases q:B<abs (value (fun i=>1+v i)-Z)/sqrt k
    · exact Or.inl ⟨k,kp,km,q⟩
    · refine Or.inr ⟨k,kp,km,?_⟩
      change B<abs (value (fun _=>1)-Z)/sqrt k
      have sub:=packetStep_free_difference m v (fun i=>J (logCell i) z) k
      change value (fun i=>1+v i)-value (fun _=>1)=value v at sub
      have H:=div_le_div_of_nonneg_right (abs_sub_le (value (fun i=>1+v i)) Z (value (fun _=>1))) (sqrt_nonneg (k:ℝ))
      rw [sub,abs_sub_comm Z,add_div] at H
      change 4*gridCutAllowance m r w k<abs (value v)/sqrt k at large
      dsimp only [B] at q ⊢
      linarith only [not_lt.mp q,large,H]

#print axioms unretained_free_rotation_price
end KiwiLean.R007.Gaussian
