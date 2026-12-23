import KiwiLean.R404.Dec23CamiaPublishedConnections
import KiwiLean.R404.Dec23SharedSquareCorrelator

/-! GPS (Garban–Pete–Schramm, arXiv:1008.1378, Proposition 5.3) and
Camia (arXiv:2203.08167, Theorem 1.1) at the **same** two open triangular
sites 0 and 2n along the horizontal lattice axis, in mesh 1/n. Their
Euclidean separation is exactly two, so GPS's outer radius d/2 is one.
Only this one fixed-distance specialization of the two published results
is needed. No equal or previously convergent one-arm factors are assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Function KiwiLean.R398.Arm
open scoped Topology ENNReal

def pairAtDistanceTwo (n:ℕ):Set Config:={ω|Walk (openSites ω) 0 (2*(n:ℤ),0)}

def twoAxisCoordinates (i:Fin 2):ℝ×ℝ:=if i=0 then 0 else (2,0)

private theorem twoAxis_injective:Injective twoAxisCoordinates:=by
  intro i j eq
  have first:=congrArg (fun z:ℝ×ℝ=>z.1) eq
  fin_cases i <;> fin_cases j <;> norm_num [twoAxisCoordinates] at *

theorem integer_axis_pair_event (n:ℕ):
    camiaConnected 0 (fun i=>latticeFloorSite (n:ℝ) (twoAxisCoordinates i))=pairAtDistanceTwo n:=by
  have a:latticeFloorSite (n:ℝ) (twoAxisCoordinates 0)=0:=by simp [twoAxisCoordinates,latticeFloorSite_zero]
  have b:latticeFloorSite (n:ℝ) (twoAxisCoordinates 1)=(2*(n:ℤ),0):=by
    change (⌊(n:ℝ)*2⌋,⌊(n:ℝ)*0⌋)=_
    have e:(n:ℝ)*2=((2*(n:ℤ):ℤ):ℝ):=by push_cast;ring
    rw [e,Int.floor_intCast,mul_zero,Int.floor_zero]
  ext ω
  constructor
  · intro h
    change Walk (openSites ω) _ _
    simpa only [a,b] using h (1:Fin 2)
  · intro h i
    change Walk (openSites ω) (latticeFloorSite (n:ℝ) (twoAxisCoordinates 0)) _
    rw [a]
    fin_cases i
    · change Walk (openSites ω) 0 (latticeFloorSite (n:ℝ) (twoAxisCoordinates (0:Fin 2)))
      rw [a];exact Walk.refl (show Walk (openSites ω) 0 (2*(n:ℤ),0) from h).1
    · change Walk (openSites ω) 0 (latticeFloorSite (n:ℝ) (twoAxisCoordinates (1:Fin 2)))
      rw [b];exact h

theorem camia_distance_two_ratio (raw:CamiaPlaneConnectionLaw):
    ∃P:ℝ,0<P ∧ Tendsto (fun n:ℕ=>(siteLaw critical).real (pairAtDistanceTwo n)/((siteLaw critical).real (camiaCircleArm (n:ℝ)))^2) atTop (𝓝 P):=by
  let z:=equilateralCoordinates ∘ twoAxisCoordinates
  let u:=fun η:ℝ=>fun i:Fin 2=>latticeFloorSite η⁻¹ (twoAxisCoordinates i)
  obtain ⟨P,pp,C⟩:=raw 0 z (equilateralCoordinates_injective.comp twoAxis_injective)
  have cv (i:Fin 2):Tendsto (fun η:ℝ=>η • equilateral (u η i)) (𝓝[>]0) (𝓝 (z i)):=by
    simpa only [u,z,Function.comp_def,scaledEquilateral,inv_inv] using
      (tendsto_scaledEquilateral_floor (twoAxisCoordinates i)).comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  have L:=(((C u cv).comp (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ))).comp tendsto_natCast_atTop_atTop)
  refine ⟨P,pp,L.congr ?_⟩
  intro n
  change (siteLaw critical).real (camiaConnected 0 (u (n:ℝ)⁻¹)) /
    ((siteLaw critical).real (camiaCircleArm ((n:ℝ)⁻¹)⁻¹))^2=_
  simp only [u,inv_inv,integer_axis_pair_event]

/-- At the ordinary area measurement's own normalization, not merely
along one chosen subsequence or modulo a slowly varying factor. The
raw second hypothesis is precisely the shared-numerator GPS statement
at d=2; E is the actual GPS one-arm event under its chosen convention. -/
theorem critical_area_unit_from_two_papers {c:ℝ}(cp:0<c)
    (disk:Tendsto (fun R:ℝ=>R^armExponent*diskProb R) atTop (𝓝 c))
    (raw:CamiaPlaneConnectionLaw)(E:ℕ→Set Config){Q:ℝ}(qp:0<Q)
    (gps:Tendsto (fun n:ℕ=>(siteLaw critical).real (pairAtDistanceTwo n)/((siteLaw critical).real (E n))^2) atTop (𝓝 Q)):
    ∃C:ℝ,0<C ∧ Tendsto (fun n:ℕ=>(n:ℝ)^armExponent*(siteLaw critical).real (E n)) atTop (𝓝 C):=by
  obtain ⟨P,pp,A⟩:=camia_distance_two_ratio raw
  let a:=fun n:ℕ=>(siteLaw critical).real (camiaCircleArm (n:ℝ))
  let b:=fun n:ℕ=>(siteLaw critical).real (E n)
  have ratio:Tendsto (fun n=>b n/a n) atTop (𝓝 (Real.sqrt (P/Q))):=
    scaling_from_shared_square_correlator (fun _=>measureReal_nonneg) (fun _=>measureReal_nonneg) pp qp A gps
  have H:Tendsto (fun n:ℕ=>(n:ℝ)^armExponent*a n) atTop (𝓝 c):=(camia_hex_disk_prefactor disk).comp tendsto_natCast_atTop_atTop
  refine ⟨c*Real.sqrt (P/Q),mul_pos cp (Real.sqrt_pos.mpr (div_pos pp qp)),(H.mul ratio).congr' ?_⟩
  filter_upwards [H.eventually (eventually_gt_nhds cp)] with n hi
  have nz:a n≠0:=by intro z;change 0<(n:ℝ)^armExponent*a n at hi;rw [z,mul_zero] at hi;exact hi.false
  change (n:ℝ)^armExponent*a n*(b n/a n)=(n:ℝ)^armExponent*b n
  field_simp [nz]

#print axioms integer_axis_pair_event
#print axioms camia_distance_two_ratio
#print axioms critical_area_unit_from_two_papers
end KiwiLean.R404.Triangular.RecordCross
end
