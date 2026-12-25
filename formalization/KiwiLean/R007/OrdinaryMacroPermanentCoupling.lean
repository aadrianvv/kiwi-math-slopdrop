import KiwiLean.R007.OrdinaryPermanentAllBudgets
import KiwiLean.R007.OrdinaryPermanentSample
import KiwiLean.R007.OrdinaryPermanentWhiteRead
import KiwiLean.R007.OrdinaryMacroUniformCoupling
import KiwiLean.R007.OrdinaryMacroRelativeRate
/-! Genuine small-o(sqrt m) simultaneous replacement of ALL cuts in the
single permanently marked physical Gibbs experiment, even those right
at its terminal rank. Unlike a comparison only in the bulk, the
replacement preserves the finite-temperature shape and the fresh
right-end Gaussian direction. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

def permanentThermalRead {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}(J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    {m:ℕ}(M:ℝ)(k:ℕ)(z:PermanentSample Ω m):ℝ:=
  sqrt 2*(@packetStep m (fun i=>1+hybridOwnCoeff m M i) (fun i=>J (logCell i) z.1.1.1) k+
          @packetStep m (hybridReserveCoeff m M) (fun i=>J (logCell i) z.1.1.2) k)

theorem permanent_true_macro_price {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P](J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)(p:ℕ)(p48:48≤p):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M){ι:Type}[Countable ι]
    {T:ℝ}(t h:ι→ℝ)(_T1:1≤T)(_length:log ((m:ℝ)+1)≤T)(_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤h i)
    {y:ℝ},0<y→
    let A:={z:Ω|∀i,J (interior T (t i)) z≤h i}
    let Q:=(((P.restrict A).prod P).prod P).prod (permanentUniforms m)
    let d:ℝ:=Nat.log 2 m+1
    Q.real {z|∃k:ℕ,2*d*y<abs (lowGap M (permanentGibbsPair J hm mp lim z) k-permanentThermalRead J M k z)}
      ≤P.real A*(2*d*(C*sqrt (1*((2*(m:ℝ))^((1/2:ℝ)-1/192))^(2*p)/y^(2*p)))):=by
  obtain ⟨C,c0,S⟩:=permanent_all_packet_budgets J law p p48
  refine ⟨C,c0,?_⟩
  intro m hm M mp lim ι _ T t h T1 length times levels y yp A Q d
  let X:=PermanentSample Ω m
  let g:=fun (e:Bool)(z:X)(b:PacketIndex m)=>permanentWingInput J M e z b
  let v:=fun (e:Bool)(z:X)(b:PacketIndex m)=>roundedSeedValues (singletonFree b)
      (packet_limits hm b).2.1 (hybridHeat M b) (hybrid_heat_pos mp b)
      (fun _ hi=>hybrid_heat_cap hm mp lim b hi) (packetHeat M b) (g e z b) (wingSide e (z.2 b))
  let f:=fun (e:Bool)(b:PacketIndex m)(k:ℕ)(z:X)=>∑i∈range (packetCount b),rowWeight k (packetStart b) i*
      observedError (packetHeat M b) (packetHeat_pos mp b) (v e z b) (g e z b) i
  have E:=S hm mp lim t h T1 length times levels
  choose B path cost using E
  have G:=entire_macro_uniform_coupling Q hm B f (P.real A) C 1 p measureReal_nonneg c0 zero_le_one path cost yp
  have R:=permanent_white_gap J hm M A (permanentUniforms m)
  have incl:{z|∃k:ℕ,2*d*y<abs (lowGap M (permanentGibbsPair J hm mp lim z) k-permanentThermalRead J M k z)}
       ≤ᵐ[Q] {z|∃k:ℕ,2*d*y<abs ((∑b:PacketIndex m,f false b k z)-(∑b:PacketIndex m,f true b k z))}:=by
    filter_upwards [R] with z eq
    rintro ⟨k,bad⟩
    refine ⟨k,?_⟩
    have H:=exact_paired_durfee_cuts hm mp k (v false z) (v true z) (g false z) (g true z)
    change lowGap M (permanentGibbsPair J hm mp lim z) k-
        whiteGap (unpackPhysical hm (g false z)) (unpackPhysical hm (g true z)) k=
        (∑b:PacketIndex m,f true b k z)-(∑b:PacketIndex m,f false b k z) at H
    have H':whiteGap (unpackPhysical hm (g false z)) (unpackPhysical hm (g true z)) k=permanentThermalRead J M k z:=eq k
    rw [H'] at H
    rwa [H,abs_sub_comm] at bad
  exact ((ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae incl)).trans G).trans_eq (by ring)
#print axioms permanent_true_macro_price
end KiwiLean.R007.BlockApprox

