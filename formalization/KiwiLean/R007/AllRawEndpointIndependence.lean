import KiwiLean.R007.ActualRawEndpointLimits
import KiwiLean.R007.AllRawCapSpace
/-! Genuine conditional independence in the separated-end limit. Marks may
use *any* supported square-integrable loading, including the true first white
packet; no regularity or continuity of the mark is needed. The single-end
limits may vanish: only unmarked soft acceptance is divided out. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem actual_raw_endpoint_independence {Ω:Type} [MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P]{J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}
    (law:∀ y,HasLaw ⇑(J y) (gaussianReal 0 (‖y‖₊^2)) P)
    {R D η:ℝ}(hD:0≤D)(hη:0<η){α β:Type}[Countable α][Countable β]
    (u:α→Driving)(v:β→Driving)(su:∀i,sheetSupported (Ioc 0 R) (u i))
    (sv:∀i,sheetSupported (Ioc 0 R) (v i))
    {A:Set (α→ℝ)}{B:Set (β→ℝ)}(mA:MeasurableSet A)(mB:MeasurableSet B):
    let q:=fun (i j:Bool) T=>P.real (rawMarkedSoft J T R D η u v (optionalRaw i A) (optionalRaw j B))/softMass P J T D η
    ∃l r:ℝ,Tendsto (q true false) atTop (𝓝 l) ∧ Tendsto (q false true) atTop (𝓝 r) ∧
             Tendsto (q true true) atTop (𝓝 (l*r)):=by
  intro q
  obtain ⟨θ,C,_,Cpos,hard,h⟩:=actual_raw_endpoint_limits law
  obtain ⟨k,lim,ind⟩:=h hD hη u v (fun i=>supported_raw_in_cap_span (su i))
    (fun i=>supported_raw_in_cap_span (sv i)) su sv mA mB
  have empty(T:ℝ):P.real (rawMarkedSoft J T R D η u v (optionalRaw false A) (optionalRaw false B))=
       softMass P J T D η:=by
    simp [rawMarkedSoft,optionalRaw,rawEndpointMark,softMass]
  have den:Tendsto (fun T=>exp (θ*T)*softMass P J T D η) atTop (𝓝 (k false false)):=by
    simpa only [empty] using lim false false
  obtain ⟨_,bound⟩:=soft_scale_bounds law hD hη Cpos hard
  have kpos:0<k false false:=(half_pos Cpos).trans_le (ge_of_tendsto den (bound.mono fun _ H=>H.1))
  have rr(i j:Bool):Tendsto (q i j) atTop (𝓝 (k i j / k false false)):=by
    apply ((lim i j).div den kpos.ne').congr
    intro T
    change exp (θ*T)*P.real (rawMarkedSoft J T R D η u v (optionalRaw i A) (optionalRaw j B))/(exp (θ*T)*softMass P J T D η)=_
    exact mul_div_mul_left _ _ (exp_ne_zero (θ*T))
  refine ⟨_,_,rr true false,rr false true,?_⟩
  have eq:k true true/k false false=(k true false/k false false)*(k false true/k false false):=by
    field_simp [kpos.ne']
    linear_combination ind
  rw [←eq];exact rr true true
#print axioms actual_raw_endpoint_independence
end KiwiLean.R007.Gaussian
