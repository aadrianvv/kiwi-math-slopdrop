import KiwiLean.R007.GlobalRotatedExperiment
import KiwiLean.R007.RotatedPhysicalPacket
import KiwiLean.R007.RetainedGibbsProjection
/-! Read a single true geometric wing of the globally rotated physical
experiment after retaining a wall on the unrotated first white sheet.
The auxiliary reserve and the sum sheet are independent before sampling;
the resulting two geometric wings need not be independent after retention. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem realised_rotated_wing_price {Ω B ι:Type}[Fintype B][MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P]{J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P){L n:ℕ}(lp:0<L)(nl:n≤L)
    (h:ℕ→ℝ)(hp:∀i,0<h i)(a:Fin n→ℝ){T:ℝ}(t k:ι→ℝ)(T₁:1≤T)(finish:Real.log ((L:ℝ)+n)≤T)
    (times:∀i,t i∈Set.Icc 0 T)(levels:∀i,0≤k i)(b:B)(e:Bool)
    (sample:(Fin n→ℝ)→unitInterval→((Fin n→ℕ)×ℝ))(ms:Measurable (Function.uncurry sample))(C:ℝ):
    let w:=dyadicPriceWindow t k lp nl h T₁ finish times levels
    let G:=normalCells (windowVars h hp) n
    let U:Measure unitInterval:=volume
    let Q:=(((P.restrict (w.accept J)).prod P).prod P).prod (Measure.pi fun _:B=>U.prod U)
    let cells:=fun (x:Ω)(i:Fin n)=>J (logDyadicLoad L i.val h) x
    let X:=((Ω×Ω)×Ω)×(B→unitInterval×unitInterval)
    let g:=fun z:X=>wingSide e (realWingChannels a ((cells z.1.1.1,cells z.1.1.2),cells z.1.2))
    let out:=fun z:X=>sample (g z) (wingSide e (z.2 b))
    WingBound (((w.kept J).prod G).prod G) (P.real (w.accept J)*C) h hp L sample (fun z=>wingSide e (reserveDecode a z))→
    (∀ᵐz ∂Q,∀d:ℕ,abs (∑i∈range n,rowWeight d L i*
       observedError h hp (out z).1 (g z) i)≤min 1 ((d:ℝ)/L)*(out z).2) ∧
    ∀r:ℕ,96≤r→Even r→∀x:ℝ,0<x→Q.real {z|x≤(out z).2}≤
       P.real (w.accept J)*C*Real.sqrt (slabC r*((2*(n:ℝ))^((1/2:ℝ)-1/192))^r/x^r):=by
  intro w G U Q cells X g out Bnd
  let V:=(((((Fin n⊕(ι⊕Bool))→ℝ)×(Fin n→ℝ))×(Fin n→ℝ))×unitInterval)
  let F:=fun z:X=>(((w.packet J z.1.1.1,cells z.1.1.2),cells z.1.2),wingSide e (z.2 b))
  have J₁:MeasurePreserving (w.packet J) (P.restrict (w.accept J)) (w.kept J):=
    ⟨Measurable.of_eval (fun _=>eval_meas J _),rfl⟩
  have S:MeasurePreserving cells P G:=log_dyadic_white_cells J law L n h hp
  have R:MeasurePreserving (fun z:unitInterval×unitInterval=>wingSide e z) (U.prod U) U:=by
    cases e
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  have M:MeasurePreserving F Q ((((w.kept J).prod G).prod G).prod U):=
    ((J₁.prod S).prod S).prod (R.comp (measurePreserving_eval (fun _:B=>U.prod U) b))
  let D:=fun z:V=>sample (wingSide e (reserveDecode a z.1)) z.2
  have mpre:Measurable (fun z:V=>(D z).2):=by
    have read:Measurable (fun z:V=>fun i:Fin n=>keepGain (a i)*noiseCellRead z.1.1.1 i+
        a i*z.1.1.2 i):=Measurable.of_eval (fun i=>by unfold noiseCellRead;fun_prop)
    have mpair:Measurable (fun z:V=>mixedPair ((fun i=>keepGain (a i)*noiseCellRead z.1.1.1 i+a i*z.1.1.2 i),z.1.2)):=
      (mixed_cell_pair (windowVars h hp) n).measurable.comp (read.prodMk (measurable_snd.comp measurable_fst))
    have me:Measurable (fun z:V=>wingSide e (reserveDecode a z.1)):=by
      cases e
      · exact measurable_fst.comp mpair
      · exact measurable_snd.comp mpair
    exact measurable_snd.comp (ms.comp (me.prodMk measurable_snd))
  constructor
  · exact M.quasiMeasurePreserving.ae Bnd.1
  · intro r hr he x xp
    exact (global_packet_event M {z:V|x≤(D z).2} (measurableSet_le measurable_const mpre)).trans_le
      (Bnd.2 r hr he x xp)
#print axioms realised_rotated_wing_price
end KiwiLean.R007.BlockApprox
