import KiwiLean.R007.FreshLetterRetainedCost
import KiwiLean.R007.OrdinaryJointPacketLaw
import KiwiLean.R007.FixedSeedGibbsSampler
/-! Genuine fresh exponential singleton on the already-chosen original
experiment. The independent randomizer is not adjoined after retaining
a wall. The other coordinates may already be strongly dependent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem realised_fresh_singleton {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P]{J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀ {ι B:Type}[Countable ι][Fintype B]
    {T:ℝ}(t k:ι→ℝ)(_T1:1≤T)(_finish:log 2≤T)(_times:∀i,t i∈Icc 0 T)(_levels:∀i,0≤k i)
    (b:B)(e:Bool)(p:ℕ)(_pp:0<p),
    let U:Measure unitInterval:=volume
    let A:={z:Ω|∀i,J (interior T (t i)) z≤k i}
    let Q:=(((P.restrict A).prod P).prod P).prod (Measure.pi fun _:B=>U.prod U)
    let X:=((Ω×Ω)×Ω)×(B→unitInterval×unitInterval)
    let cells:=fun (x:Ω)(i:Fin 1)=>J (logDyadicLoad 1 i.val (fun _=>1)) x
    let f:=fun z:X=>(freshExpVector 1 (wingSide e (z.2 b)) 0,
        wingSide e (realWingChannels (fun _:Fin 1=>0) ((cells z.1.1.1,cells z.1.1.2),cells z.1.2)) 0)
    let H:=unitExp.prod (gaussianReal 0 (windowVars (fun _=>1) (fun _=>zero_lt_one) 0))
    (∀ᵐz ∂Q,∀a:ℝ,∀h:0<a,a≤1→abs (a*centeredGeo (expSuccess a h) (rounded a (f z).1)-(f z).2)
       ≤freshCellBudget (f z)) ∧ ∀x:ℝ,0<x→Q.real {z|x≤freshCellBudget (f z)}≤
       P.real A*C*sqrt ((∫w,freshCellBudget w^p ∂H)/x^p):=by
  obtain ⟨C,cfin,applyBill⟩:=true_two_wing_packet_likelihood law
  refine ⟨C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro ι B _ _ T t k T1 finish times levels b e p pp U A Q X cells f H
  let G:=normalCells (windowVars (fun _=>1) (fun _=>zero_lt_one)) 1
  let D:=fun z:(Fin 1→ℝ)×unitInterval=>(freshExpVector 1 z.2 0,z.1 0)
  have Dlaw:MeasurePreserving D (G.prod U) H:=by
    have GG:MeasurePreserving (fun z:Fin 1→ℝ=>z 0) G
        (gaussianReal 0 (windowVars (fun _=>1) (fun _=>zero_lt_one) 0)):=
      measurePreserving_eval _ 0
    have EE:MeasurePreserving (fun z:unitInterval=>freshExpVector 1 z 0) U unitExp:=
      (measurePreserving_eval (fun _:Fin 1=>unitExp) 0).comp (fresh_exp_vector_law 1)
    exact Measure.measurePreserving_swap.comp (GG.prod EE)
  let _ : IsProbabilityMeasure H:=by dsimp only [H];infer_instance
  have two:=applyBill t k (L:=1) (n:=1) (by decide) le_rfl (fun _=>1) (fun _=>zero_lt_one)
    (fun _=>0) (fun _=>le_rfl) (fun _=>zero_le_one) T1 (by norm_num only [Nat.cast_one,one_add_one_eq_two];exact finish) times levels b H D Dlaw
  let g:=fun z:X=>realWingChannels (fun _:Fin 1=>0) ((cells z.1.1.1,cells z.1.1.2),cells z.1.2)
  let both:=fun z:X=>(D ((g z).1,(z.2 b).1),D ((g z).2,(z.2 b).2))
  change Measurable both ∧ PacketL2Bill (Q.map both) (H.prod H) (P A*C) at two
  have sideLaw:MeasurePreserving (wingSide e : (ℝ×ℝ)×(ℝ×ℝ)→ℝ×ℝ) (H.prod H) H:=by
    cases e
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  have feq:f = wingSide e ∘ both:=by cases e <;>rfl
  have fm:Measurable f:=by rw [feq];exact sideLaw.measurable.comp two.1
  have read:MeasurePreserving f Q (Q.map f):=⟨fm,rfl⟩
  have B₁:PacketL2Bill (Q.map f) H (P A*C):=by
    rw [feq,←Measure.map_map sideLaw.measurable two.1]
    exact decoded_packet_push_bill two.2 sideLaw
  have price:=fresh_letter_uniform_cost id (MeasurePreserving.id H)
    (ENNReal.mul_ne_top (measure_ne_top P A) cfin) B₁ p pp
  constructor
  · exact read.quasiMeasurePreserving.ae price.1
  · intro x xp
    have me:MeasurableSet {w:ℝ×ℝ|x≤freshCellBudget w}:=by
      apply measurableSet_le measurable_const
      unfold freshCellBudget
      fun_prop
    have E:=global_packet_event read _ me
    exact E.trans_le (by simpa only [id_eq,ENNReal.toReal_mul,Measure.real] using price.2 x xp)
#print axioms realised_fresh_singleton
end KiwiLean.R007.BlockApprox
