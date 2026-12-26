import KiwiLean.R007.DyadicPhysicalPath
import KiwiLean.R007.GaussianCellDisintegration
import KiwiLean.R007.PhysicalCellWhiteLaw
import KiwiLean.R007.WeightedPrefix
/-! Full finite dyadic path coupling on the *original* physical
white-noise space with its optional marks; all geometric coordinates
are simultaneously coupled to the actual white-noise increments.
The price bounds all actual monotone cut weights via a single prefix
maximum. No independence of a marked event is asserted here. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open MeasureTheory ProbabilityTheory Filter Real Finset KiwiLean.R007.BlockFourier KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory

def observedError {d:ℕ}(h:ℕ→ℝ)(hp:∀i,0<h i)(x:Fin d→ℕ)(v:Fin d→ℝ)(i:ℕ):ℝ:=
  if hi:i<d then h i*centeredGeo (expSuccess (h i) (hp i)) (x ⟨i,hi⟩)-v ⟨i,hi⟩ else 0
theorem observed_durfee_cuts {d:ℕ}(h:ℕ→ℝ)(hp:∀i,0<h i)(x:Fin d→ℕ)(v:Fin d→ℝ)(k L:ℕ)
    (lp:0<L){n:ℕ}(hn:n≤d):
    |∑i∈range n,rowWeight k L i*observedError h hp x v i|≤
      min 1 ((k:ℝ)/L)*runAbs (observedError h hp x v) d:=
  actual_durfee_weighted_error k L n lp _ _ (fun _t ht=>pref_le_runAbs _ (ht.trans hn))

theorem marked_dyadic_path {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    (j origin:ℕ)(h:ℕ→ℝ)(hp:∀i,0<h i)(cap:∀i<fullLength j,h i≤1)
    (J:Lp ℝ 2 (volume:Measure ℝ)→ₗᵢ[ℝ]Lp ℝ 2 P)
    (hJ:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    let l:=chunkLength j;let m:=chunkCount j;let d:=m*l
    let W:=fun w:Ω=>fun i:Fin d=>J (weightedCellLoad origin i.val h) w
    ∃Q:Measure (Ω×(Fin m→CellRow l)), IsProbabilityMeasure Q ∧
       MeasurePreserving Prod.fst Q P ∧
       MeasurePreserving (fun z:Ω×(Fin m→CellRow l)=>originalPath z.2) Q
         (blockLaw (fun i:Fin d=>expSuccess (h i.val) (hp i.val))) ∧
       ∀p:ℕ,96≤p→Even p→
         let F:=fun z:Ω×(Fin m→CellRow l)=>runAbs (observedError h hp (originalPath z.2) (W z.1)) d
         Integrable (fun z=>(F z)^p) Q ∧
           (∫z,(F z)^p ∂Q)≤slabC p*((fullLength j:ℝ)^((1/2:ℝ)-1/192))^p:=by
  intro l m d W
  let v:=fun i=>letterVariance (expSuccess (h i) (hp i)) (h i)
  obtain ⟨μ,pm,X,Y,price⟩:=dyadic_original_path j h hp cap
  let _:IsProbabilityMeasure μ:=pm
  have WL:MeasurePreserving W P (normalCells v d):=physical_white_cells J hJ origin d h hp
  obtain ⟨Q,pQ,S,T,e⟩:=lift_equal_cell_vectors P μ W normalPath WL.measurable Y.measurable (WL.map_eq.trans Y.map_eq.symm)
  refine ⟨Q,pQ,S,X.comp T,?_⟩
  intro p large ev F
  let F0:=fun z:Fin m→CellRow l=>runAbs (physicalCellError h hp z) d
  have H:=price p large ev
  have E:(fun z:Ω×(Fin m→CellRow l)=>(F z)^p)=ᵐ[Q](fun z=>(F0 z.2)^p):=by
    filter_upwards [e] with z eq
    dsimp only [F]
    rw [←eq];rfl
  have fM:Measurable F0:=(runAbs_meas d).comp (Measurable.of_eval (physical_path_meas h hp))
  have JI:=T.hasLaw.integrable_comp (f:=fun z=>(F0 z)^p) H.1
  refine ⟨JI.congr E.symm,?_⟩
  rw [integral_congr_ae E]
  exact (T.hasLaw.integral_comp (f:=fun z=>(F0 z)^p) (fM.pow_const p).aestronglyMeasurable).trans_le H.2

#print axioms observed_durfee_cuts
#print axioms marked_dyadic_path
end KiwiLean.R007.BlockApprox
