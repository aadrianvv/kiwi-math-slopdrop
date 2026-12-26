import KiwiLean.R007.TwoWingCutCensus
import KiwiLean.R007.OriginalGibbsWitness
import KiwiLean.R007.OriginalWingCutDecomposition
/-! Genuine Boltzmann arrays against the actual locally sampled, variance-
matched white cells: one experiment for every wall and every integer cut.
Neither the error nor its probability carries a factor equal to the number
of partition thresholds. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem canonical_gibbs_cut_census {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(_hM:(m:ℝ)≤M),
    let U:Measure unitInterval:=volume
    let V:=Measure.pi fun _:PacketIndex m=>U.prod U
    let Ω':=(Ω×Ω)×(PacketIndex m→unitInterval×unitInterval)
    let cells:=fun (w:Ω)(b:PacketIndex m)(i:Fin (packetCount b))=>J (logDyadicLoad (packetStart b) i.val (packetHeat M b)) w
    let input:=fun (e:Bool)(z:Ω')=>unpackPhysical hm (fun b=>wingSide e (mixedPair (cells z.1.1 b,cells z.1.2 b)))
    ∃arrays:Ω'→(Fin m→ℕ)×(Fin m→ℕ),MeasurePreserving arrays ((P.prod P).prod V) (pairLaw (expTilt M mp) m) ∧
      ∀{ι:Type}[Countable ι]{T:ℝ}(t k:ι→ℝ)(_T₁:1≤T)(_Tbig:Real.log ((m:ℝ)+1)≤T)
        (_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤k i),
      let A:={w|∀i,J (interior T (t i)) w≤k i}
      let Q:=((P.restrict A).prod P).prod V
      ∀ {wall r : ℝ} {p : ℕ}, (48 ≤ p) → (0 < wall) → (packetGain < r) →
        (1 / Real.sqrt 2 < r) → (r ≤ 1) →
      let F:=fun d:ℕ=>2*(Real.sqrt 2*wall*r^(packetDepth (Nat.log 2 m) (Nat.log 2 d))*
                    (2/(1-(1/Real.sqrt 2)/r)))
      Q.real {z|∃d:ℕ,0<d ∧ d≤m ∧ F d<
        abs (lowGap M (arrays z) d-whiteGap (input false z) (input true z) d)/Real.sqrt d}≤
        2*(P.real A*C*(Real.sqrt (slabC (2*p)*packetFactor^(2*p))/wall^p)*2/(1-(packetGain/r)^p)):=by
  obtain ⟨C,c0,S⟩:=original_gibbs_witness J law
  refine ⟨C,c0,?_⟩
  intro m hm M mp lim U V Ω' cells input
  obtain ⟨s,_ms,valid,prices⟩:=S hm mp lim
  let g:=fun (b:PacketIndex m)(e:Bool)(z:Ω')=>wingSide e (mixedPair (cells z.1.1 b,cells z.1.2 b))
  let v:=fun (b:PacketIndex m)(e:Bool)(z:Ω')=>s b (g b e z) (wingSide e (z.2 b))
  let arrays:=fun (z:Ω')=>(unpackPhysical hm (fun b=>(v b false z).1),unpackPhysical hm (fun b=>(v b true z).1))
  refine ⟨arrays,valid,?_⟩
  intro ι _ T t k T₁ Tbig times levels A Q wall r p hp wp br ar r1 F
  let B:=fun (e:Bool)(b:PacketIndex m)(z:Ω')=>(v b e z).2
  let f:=fun (e:Bool)(b:PacketIndex m)(d:ℕ)(z:Ω')=>∑i∈range (packetCount b),
        rowWeight d (packetStart b) i*observedError (packetHeat M b) (packetHeat_pos mp b) (v b e z).1 (g b e z) i
  have P₁(b:PacketIndex m)(e:Bool):∀ᵐz ∂Q,∀d:ℕ,abs (f e b d z)≤min 1 ((d:ℝ)/packetStart b)*B e b z:=
    (prices t k T₁ Tbig times levels b e).1
  have P₂(b:PacketIndex m)(e:Bool)(y:ℝ)(yp:0<y):Q.real {z|y≤B e b z}≤P.real A*C*
      Real.sqrt (slabC (2*p)*((2*(packetCount b:ℝ))^((1/2:ℝ)-1/192))^(2*p)/y^(2*p)):=
    (prices t k T₁ Tbig times levels b e).2 (2*p) (by omega) (by exact even_two_mul p) y yp
  have s0:0≤slabC (2*p):=by unfold slabC;positivity [slabB_nonneg (2*p)]
  have L:=two_wing_cut_census Q hm B f r wall (P.real A) C (slabC (2*p)) p (by omega)
    br ar r1 wp measureReal_nonneg c0 s0 (fun e b=>P₁ b e) (fun e b=>P₂ b e)
  apply (measureReal_mono (s₂:= {z|∃d:ℕ,0<d ∧ d≤m ∧ F d<abs ((∑b:PacketIndex m,f false b d z)-
         (∑b:PacketIndex m,f true b d z))/Real.sqrt d}) ?_ (measure_ne_top Q _)).trans L
  rintro z ⟨d,dp,dm,bad⟩
  refine ⟨d,dp,dm,?_⟩
  have E:=exact_paired_durfee_cuts hm mp d (fun b=>(v b false z).1) (fun b=>(v b true z).1)
    (fun b=>g b false z) (fun b=>g b true z)
  change lowGap M (arrays z) d-whiteGap (input false z) (input true z) d=
    (∑b:PacketIndex m,f true b d z)-(∑b:PacketIndex m,f false b d z) at E
  rwa [E,abs_sub_comm] at bad
#print axioms canonical_gibbs_cut_census
end KiwiLean.R007.BlockApprox
