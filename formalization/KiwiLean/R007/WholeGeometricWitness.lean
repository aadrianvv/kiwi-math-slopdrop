import KiwiLean.R007.PhysicalPacketFamily
import KiwiLean.R007.MixGaussianCells
import KiwiLean.R007.ActualRareWingDecoder
import KiwiLean.R007.IndependentPacketZip
/-! An actual joint constructive representation of **all** discrete wings by the
real reference-difference sheet, an independent copy for the sum, and two local
uniforms per disjoint dyadic packet. The base law is the original product law of
the full finite family, not a collection of separate existential couplings.
Truncating the final packet is allowed and introduces no outside cell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem whole_geometric_witness {Ω B:Type} [Fintype B] [MeasurableSpace Ω] {P:Measure Ω}
    [IsProbabilityMeasure P] (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (L n:B→ℕ)(h:B→ℕ→ℝ)(hp:∀b i,0<h b i)(size:∀b,0<n b)(positive:∀b,0<L b)(trunc:∀b,n b≤L b)(cap:∀b i,i<n b→h b i≤1)
    (disj:Function.Injective (fun j:Σ b,Fin (n b)=>L j.1+j.2.val)):
    let G:=fun b=>normalCells (windowVars (h b) (hp b)) (n b)
    let H:=fun b=>blockLaw (windowRates (n:=n b) (h b) (hp b))
    let white:=fun w b (i:Fin (n b))=>J (logDyadicLoad (L b) i.val (h b)) w
    let U:Measure unitInterval:=volume
    ∃C:ℝ, 0≤C ∧ ∃sample:(b:B)→(Fin (n b)→ℝ)→unitInterval→((Fin (n b)→ℕ)×ℝ),
      (∀b,Measurable (Function.uncurry (sample b))) ∧
      (∀b,MeasurePreserving (fun z=>(sample b z.1 z.2).1) ((G b).prod U) (H b)) ∧
      (∀b:B,∀{ι:Type}[Countable ι]{T:ℝ}(t k:ι→ℝ) (T₁:1≤T)(finish:Real.log ((L b:ℝ)+n b)≤T)
        (times:∀i,t i∈Set.Icc 0 T)(levels:∀i,0≤k i),
        let w:=dyadicPriceWindow t k (positive b) (trunc b) (h b) T₁ finish times levels
        ∀e:Bool,WingBound ((w.kept J).prod (G b)) (P.real (w.accept J)*C)
          (h b) (hp b) (L b) (sample b) (fun z=>wingSide e (decodeWings z))) ∧
      MeasurePreserving
        (fun z:(Ω×Ω)×(B→unitInterval×unitInterval) => fun b=>
          let w:=mixedPair (white z.1.1 b,white z.1.2 b)
          ((sample b w.1 (z.2 b).1).1,(sample b w.2 (z.2 b).2).1))
        ((P.prod P).prod (Measure.pi (fun _:B=>U.prod U))) (Measure.pi (fun b=>(H b).prod (H b))):=by
  intro G H white U
  obtain ⟨C,c0,valid⟩:=genuine_rare_wing_packet law
  choose sample ms F allwalls using fun b=>valid (positive b) (size b) (trunc b) (h b) (hp b) (cap b)
  let _ (b:B) : IsProbabilityMeasure (G b):=by dsimp only [G,normalCells];infer_instance
  let _ (b:B) : IsProbabilityMeasure (H b):=by dsimp only [H,blockLaw];infer_instance
  refine ⟨C,c0,sample,ms,F,?_,?_⟩
  · intro b ι _ T t k T₁ finish times levels
    exact (allwalls b t k T₁ finish times levels).2
  have W:MeasurePreserving white P (Measure.pi G):=physical_packet_family J law L n h hp disj
  have grouped:=((split_packet_product G G).symm).comp (W.prod W)
  let draw:=fun (b:B) (z:((Fin (n b)→ℝ)×(Fin (n b)→ℝ))×(unitInterval×unitInterval))=>
    let w:=mixedPair z.1
    ((sample b w.1 z.2.1).1,(sample b w.2 z.2.2).1)
  have one(b:B):MeasurePreserving (draw b) (((G b).prod (G b)).prod (U.prod U))
      ((H b).prod (H b)):=two_draws_preserve (mixed_cell_pair (windowVars (h b) (hp b)) (n b)) (F b)
  have all:=all_local_decoders (fun b=>(G b).prod (G b)) (fun _:B=>U.prod U)
    (fun b=>(H b).prod (H b)) draw one
  exact all.comp (grouped.prod (MeasurePreserving.id _))
#print axioms whole_geometric_witness
end KiwiLean.R007.BlockApprox
