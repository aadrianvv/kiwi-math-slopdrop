import KiwiLean.R007.OrdinaryFrozenCutTransfer
import KiwiLean.R007.OrdinaryJointPacketLaw
import KiwiLean.R007.FixedSeedGibbsSampler
/-! Change temperature on the very same realized whole frozen packet of
the original three-sheet experiment. The pathwise error still holds
under the true retained rare wall and at all temperatures and all cut
ranks simultaneously, not separately under a reselected coupling. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem realised_frozen_cut_read {Ω B ι:Type}[MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P]{J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    [Fintype B][Countable ι]{L n:ℕ}(lp:0<L)(np:0<n)(nl:n≤L)(b:B)(e free:Bool)
    {T:ℝ}(t k:ι→ℝ)(T1:1≤T)(finish:log ((L:ℝ)+n)≤T)
    (times:∀i,t i∈Set.Icc 0 T)(levels:∀i,0≤k i):
    let U:Measure unitInterval:=volume
    let A:={z:Ω|∀i,J (interior T (t i)) z≤k i}
    let Q:=(((P.restrict A).prod P).prod P).prod (Measure.pi fun _:B=>U.prod U)
    let X:=((Ω×Ω)×Ω)×(B→unitInterval×unitInterval)
    let h:=fun _:ℕ=>1/(L:ℝ)
    let hh:∀i,0<h i:=fun _=>one_div_pos.mpr (by exact_mod_cast lp)
    let hc:∀i<n,h i≤1:=fun _ _=>(one_div_le_one_div_of_le zero_lt_one
      (show 1≤(L:ℝ) by exact_mod_cast lp)).trans_eq (by norm_num)
    let w:=fun (z:Ω)(i:Fin n)=>J (logDyadicLoad L i.val h) z
    let pair:=fun z:X=>realWingChannels (fun _:Fin n=>0) ((w z.1.1.1,w z.1.1.2),w z.1.2)
    let x:=fun z:X=>seedValues free n np h hh hc (wingSide e (pair z)) (wingSide e (z.2 b))
    ∀ᵐz ∂Q,∀ M:ℝ,∀mp:0<M,∀_sz:(L:ℝ)^2≤M,∀k:ℕ,∀v:Fin n→ℝ,
    let a:=fun i:ℕ=>((L:ℝ)+i)/M
    abs (∑i∈range n,rowWeight k L i*observedError a (fun _=>div_pos (by positivity) mp)
      (fun i=>rounded (a i.val) (x z i)) v i)≤
    abs (∑i∈range n,rowWeight k L i*observedError h hh (fun i=>rounded (h i.val) (x z i)) v i)
      +min 1 ((k:ℝ)/L)*3:=by
  intro U A Q X h hh hc w pair x
  obtain ⟨C,cfin,applyBill⟩:=true_two_wing_packet_likelihood law
  let D:=Function.uncurry (seedValues free n np h hh hc)
  let H:=expNoise n
  let _ : IsProbabilityMeasure H:=by dsimp only [H,expNoise];infer_instance
  have B₁:=applyBill t k lp nl h hh (fun _=>0)
    (fun _=>le_rfl) (fun _=>zero_le_one) T1 finish times levels b H D
    (seed_values_exp_law free np h hh hc)
  let both:=fun z:X=>(D ((pair z).1,(z.2 b).1),D ((pair z).2,(z.2 b).2))
  change Measurable both ∧ PacketL2Bill (Q.map both) (H.prod H) (P A*C) at B₁
  have bothQ:QuasiMeasurePreserving both Q (H.prod H):=
    ⟨B₁.1,packet_bill_abs (ENNReal.mul_ne_top (measure_ne_top P A) cfin) B₁.2⟩
  have sideLaw:MeasurePreserving (wingSide e:(Fin n→ℝ)×(Fin n→ℝ)→(Fin n→ℝ)) (H.prod H) H:=by
    cases e
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  have eq:x=wingSide e ∘ both:=by cases e <;>rfl
  have Xq:QuasiMeasurePreserving x Q H:=by rw [eq];exact sideLaw.quasiMeasurePreserving.comp bothQ
  exact Xq.ae (frozen_to_original_cut_path_short L n lp nl)
#print axioms realised_frozen_cut_read
end KiwiLean.R007.BlockApprox
