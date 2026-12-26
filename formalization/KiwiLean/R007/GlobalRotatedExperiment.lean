import KiwiLean.R007.EndpointNoiseRotation
import KiwiLean.R007.WholeGeometricWitness
/-! Genuine ordinary law of the whole signed-rotation experiment: the
reference sheet, an independent reserve sheet, an independent sum sheet,
and local uniforms. The retained field may later use the FIRST sheet only.
No Gaussian surplus gets added after the physical discrete arrays are drawn. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

def realWingChannels {n:ℕ}(b:Fin n→ℝ)
    (z:((Fin n→ℝ)×(Fin n→ℝ))×(Fin n→ℝ)):(Fin n→ℝ)×(Fin n→ℝ):=
  mixedPair (fun i=>keepGain (b i)*z.1.1 i+b i*z.1.2 i,z.2)

theorem rotated_gibbs_product {Ω B:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    [Fintype B](J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (L n:B→ℕ)(h:B→ℕ→ℝ)(hp:∀b i,0<h b i)
    (disj:Function.Injective (fun j:Σ b,Fin (n b)=>L j.1+j.2.val))
    (gain:(b:B)→Fin (n b)→ℝ)(g0:∀b i,0≤gain b i)(g1:∀b i,gain b i≤1)
    (draw:(b:B)→(Fin (n b)→ℝ)→unitInterval→(Fin (n b)→ℕ))
    (H:(b:B)→Measure (Fin (n b)→ℕ))[∀b,IsProbabilityMeasure (H b)]
    (proper:∀b,MeasurePreserving (Function.uncurry (draw b))
       ((normalCells (windowVars (h b) (hp b)) (n b)).prod (volume:Measure unitInterval)) (H b)):
    let white:=fun w b (i:Fin (n b))=>J (logDyadicLoad (L b) i.val (h b)) w
    let U:Measure unitInterval:=volume
    MeasurePreserving
      (fun z:((Ω×Ω)×Ω)×(B→unitInterval×unitInterval)=>fun b=>
        let v:=realWingChannels (gain b) ((white z.1.1.1 b,white z.1.1.2 b),white z.1.2 b)
        (draw b v.1 (z.2 b).1,draw b v.2 (z.2 b).2))
      (((P.prod P).prod P).prod (Measure.pi fun _:B=>U.prod U))
      (Measure.pi fun b=>(H b).prod (H b)):=by
  intro white U
  let G:=fun b=>normalCells (windowVars (h b) (hp b)) (n b)
  let _ (b:B):IsProbabilityMeasure (G b):=by dsimp only [G,normalCells];infer_instance
  have W:MeasurePreserving white P (Measure.pi G):=physical_packet_family J law L n h hp disj
  have first:=((split_packet_product G G).symm).comp (W.prod W)
  have grouped:=((split_packet_product (fun b=>(G b).prod (G b)) G).symm).comp (first.prod W)
  let C:=fun (b:B)(z:(((Fin (n b)→ℝ)×(Fin (n b)→ℝ))×(Fin (n b)→ℝ))×(unitInterval×unitInterval))=>
       let v:=realWingChannels (gain b) z.1
       (draw b v.1 z.2.1,draw b v.2 z.2.2)
  have one(b:B):MeasurePreserving (C b) ((((G b).prod (G b)).prod (G b)).prod (U.prod U)) ((H b).prod (H b)):=by
    have mix:MeasurePreserving (realWingChannels (gain b)) (((G b).prod (G b)).prod (G b)) ((G b).prod (G b)):=
      (mixed_cell_pair (windowVars (h b) (hp b)) (n b)).comp
        ((exact_rotated_cells (windowVars (h b) (hp b)) (gain b) (g0 b) (g1 b)).prod (MeasurePreserving.id (G b)))
    let O:=fun (y:Fin (n b)→ℝ)(u:unitInterval)=>(draw b y u,(0:ℝ))
    have valid:MeasurePreserving (fun z=>(O z.1 z.2).1) ((G b).prod U) (H b):=proper b
    exact two_draws_preserve mix valid
  have all:=all_local_decoders (fun b=>((G b).prod (G b)).prod (G b)) (fun _:B=>U.prod U)
    (fun b=>(H b).prod (H b)) C one
  exact all.comp (grouped.prod (MeasurePreserving.id _))
#print axioms rotated_gibbs_product
end KiwiLean.R007.BlockApprox
