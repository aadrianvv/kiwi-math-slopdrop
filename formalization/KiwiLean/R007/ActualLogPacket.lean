import KiwiLean.R007.LogDyadicCells
import KiwiLean.R007.ActualPairPacketBill
import KiwiLean.R007.MixGaussianCells
/-! An actual dyadic interval of integer cells as a marked window. Given the
restricted difference-packet and an independent physical sum vector, both
Gaussian wings reconstructed by the decoder jointly have their product
law under the base measure; no such independence is asserted after
survival. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal

def dyadicPriceWindow {ι:Type} {T:ℝ} (t k:ι→ℝ) {L n:ℕ}(lp:0<L)(nl:n≤L)(h:ℕ→ℝ)
    (T₁:1≤T)(finish:Real.log ((L:ℝ)+n)≤T)(times:∀i,t i∈Icc 0 T)(levels:∀i,0≤k i):
    PriceWindow ι (Fin n):=
  {T:=T,a:=log L,b:=log ((L:ℝ)+n),t:=t,k:=k,u:=fun i=>logDyadicLoad L i.val h,T_one:=T₁,
   a_nonneg:=(log_dyadic_window L n lp nl).1,ab:=(log_dyadic_window L n lp nl).2.1,
   bT:=finish,width:=(log_dyadic_window L n lp nl).2.2,times:=times,levels:=levels,
   support:=log_dyadic_support L n lp h}

def noiseCellRead {ι:Type} {n:ℕ}(x:(Fin n⊕(ι⊕Bool))→ℝ)(i:Fin n):ℝ:=x (.inl i)

theorem true_local_cell_vector {Ω ι:Type}[MeasurableSpace Ω]{P:Measure Ω}
    {J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}(law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {T:ℝ}(t k:ι→ℝ){L n:ℕ}(lp:0<L)(nl:n≤L)(h:ℕ→ℝ)(hp:∀i,0<h i)
    (T₁:1≤T)(finish:log ((L:ℝ)+n)≤T)(times:∀i,t i∈Icc 0 T)(levels:∀i,0≤k i):
    let w:=dyadicPriceWindow t k lp nl h T₁ finish times levels
    MeasurePreserving noiseCellRead (w.law J) (normalCells (windowVars h hp) n):=by
  intro w
  have pm:Measurable (w.packet J):=Measurable.of_eval fun i=>eval_meas J _
  have mx:Measurable (@noiseCellRead ι n):=Measurable.of_eval fun i=>measurable_pi_apply _
  refine ⟨mx,?_⟩
  rw [PriceWindow.law,Measure.map_map mx pm]
  exact (log_dyadic_white_cells J law L n h hp).map_eq

def decodeWings {ι:Type}{n:ℕ}(z:(((Fin n⊕(ι⊕Bool))→ℝ)×(Fin n→ℝ))) :=
  mixedPair (noiseCellRead z.1,z.2)

theorem true_local_wing_pair {Ω ι:Type}[MeasurableSpace Ω]{P:Measure Ω} [IsProbabilityMeasure P]
    {J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}(law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {T:ℝ}(t k:ι→ℝ){L n:ℕ}(lp:0<L)(nl:n≤L)(h:ℕ→ℝ)(hp:∀i,0<h i)
    (T₁:1≤T)(finish:log ((L:ℝ)+n)≤T)(times:∀i,t i∈Icc 0 T)(levels:∀i,0≤k i):
    let w:=dyadicPriceWindow t k lp nl h T₁ finish times levels
    let G:=normalCells (windowVars h hp) n
    MeasurePreserving decodeWings ((w.law J).prod G) (G.prod G):=by
  intro w G
  let _ : IsFiniteMeasure ((dyadicPriceWindow t k lp nl h T₁ finish times levels).law J):=by unfold PriceWindow.law;infer_instance
  let _ : IsProbabilityMeasure (normalCells (windowVars h hp) n):=by unfold normalCells;infer_instance
  have a:=true_local_cell_vector law t k lp nl h hp T₁ finish times levels
  exact (mixed_cell_pair (windowVars h hp) n).comp (a.prod (MeasurePreserving.id G))
#print axioms true_local_cell_vector
#print axioms true_local_wing_pair
end KiwiLean.R007.Gaussian
