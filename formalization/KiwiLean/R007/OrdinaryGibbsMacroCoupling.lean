import KiwiLean.R007.OriginalRotatedGibbsWitness
import KiwiLean.R007.OriginalWingCutDecomposition
import KiwiLean.R007.OrdinaryMacroUniformCoupling
/-! Global approximation of the TRUE Gibbs array by its thermally
normalized two-wing Gaussian surrogate, on a single experiment chosen
before all walls. Unlike approximation by the unweighted persistence
process, this error is o(sqrt(m)) even for the final cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem original_gibbs_uniform_surrogate {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(_lim:(m:ℝ)≤M)
    (gain:(b:PacketIndex m)→Fin (packetCount b)→ℝ)(_g0:∀b i,0≤gain b i)(_g1:∀b i,gain b i≤1),
    let U:Measure unitInterval:=volume
    let V:=Measure.pi fun _:PacketIndex m=>U.prod U
    let Ω:=((Ω×Ω)×Ω)×(PacketIndex m→unitInterval×unitInterval)
    let w:=fun (ω:Ω)(b:PacketIndex m)(i:Fin (packetCount b))=>J (logDyadicLoad (packetStart b) i.val (packetHeat M b)) ω
    let g:=fun (b:PacketIndex m)(e:Bool)(z:Ω)=>
       wingSide e (realWingChannels (gain b) ((w z.1.1.1 b,w z.1.1.2 b),w z.1.2 b))
    let inp:=fun (e:Bool)(z:Ω)=>unpackPhysical hm (fun b=>g b e z)
    ∃F:Ω→ArrayPair m,MeasurePreserving F (((P.prod P).prod P).prod V) (pairLaw (expTilt M mp) m) ∧
     ∀{T:ℝ}{ι:Type}[Countable ι](t h:ι→ℝ)(_T1:1≤T)(_length:log ((m:ℝ)+1)≤T)
       (_times:∀i,t i∈Icc 0 T)(_levels:∀i,0≤h i){p:ℕ},48≤p→∀y:ℝ,0<y→
      let A:={z:Ω|∀i,J (interior T (t i)) z≤h i}
      let Q:=(((P.restrict A).prod P).prod P).prod V
      let d:ℝ:=Nat.log 2 m+1
      Q.real {z|∃k:ℕ,2*d*y < abs (lowGap M (F z) k-whiteGap (inp false z) (inp true z) k)}≤
        2*d*(P.real A*C*sqrt (slabC (2*p)*((2*(m:ℝ))^((1/2:ℝ)-1/192))^(2*p)/y^(2*p))):=by
  obtain ⟨C,c0,S⟩:=original_rotated_gibbs_witness J law
  refine ⟨C,c0,?_⟩
  intro m hm M mp lim gain g0 g1 U V Ω w g inp
  obtain ⟨s,_ms,B⟩:=S hm mp lim gain g0 g1
  let cert:=fun (b:PacketIndex m)(e:Bool)(z:Ω)=>s b (g b e z) (wingSide e (z.2 b))
  let F:=fun z:Ω=>(unpackPhysical hm (fun b=>(cert b false z).1),unpackPhysical hm (fun b=>(cert b true z).1))
  refine ⟨F,B.1,?_⟩
  intro T ι _ t h T1 length times levels p hp y yp A Q d
  let B₀:=fun (e:Bool)(b:PacketIndex m)(z:Ω)=>(cert b e z).2
  let f:=fun (e:Bool)(b:PacketIndex m)(k:ℕ)(z:Ω)=>∑i∈range (packetCount b),rowWeight k (packetStart b) i*
      observedError (packetHeat M b) (packetHeat_pos mp b) (cert b e z).1 (g b e z) i
  have P₁(e:Bool)(b:PacketIndex m):∀ᵐz ∂Q,∀k:ℕ,abs (f e b k z)≤min 1 ((k:ℝ)/packetStart b)*B₀ e b z:=
    (B.2 t h T1 length times levels b e).1
  have P₂(e:Bool)(b:PacketIndex m)(x:ℝ)(xp:0<x):Q.real {z|x≤B₀ e b z}≤P.real A*C*
      sqrt (slabC (2*p)*((2*(packetCount b:ℝ))^((1/2:ℝ)-1/192))^(2*p)/x^(2*p)):=
    (B.2 t h T1 length times levels b e).2 (2*p) (by omega) (even_two_mul p) x xp
  have s0:0≤slabC (2*p):=by unfold slabC;positivity [slabB_nonneg (2*p)]
  have G:=entire_macro_uniform_coupling Q hm B₀ f (P.real A) C (slabC (2*p)) p measureReal_nonneg c0 s0 P₁ P₂ yp
  apply (measureReal_mono (s₂:={z|∃k:ℕ,2*d*y<abs ((∑b:PacketIndex m,f false b k z)-(∑b:PacketIndex m,f true b k z))}) ?_ (measure_ne_top Q _)).trans G
  rintro z ⟨k,bad⟩
  refine ⟨k,?_⟩
  have E:=exact_paired_durfee_cuts hm mp k (fun b=>(cert b false z).1) (fun b=>(cert b true z).1)
    (fun b=>g b false z) (fun b=>g b true z)
  change lowGap M (F z) k-whiteGap (inp false z) (inp true z) k=
    (∑b:PacketIndex m,f true b k z)-(∑b:PacketIndex m,f false b k z) at E
  rwa [E,abs_sub_comm] at bad

#print axioms original_gibbs_uniform_surrogate
end KiwiLean.R007.BlockApprox
