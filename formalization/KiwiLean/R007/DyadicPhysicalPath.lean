import KiwiLean.R007.PhysicalMaximalMoment
import KiwiLean.R007.DyadicSlabPrice
/-! Full polynomial-saving strong approximation on a physical dyadic
partition block, simultaneously at every cell boundary. Both complete
marginals are exact. Crucially the coupling is independent of the moment
order: one actual joint law works at every even p≥96, hence at all
smaller positive orders by monotonicity on a probability space.
This is the discrete independent block step, NOT the conditioned
partition persistence equivalent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open MeasureTheory ProbabilityTheory Filter Real Finset KiwiLean.R007.BlockFourier KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem dyadic_original_path (j:ℕ)(h:ℕ→ℝ)(hp:∀i,0<h i)(cap:∀i<fullLength j,h i≤1):
    let l:=chunkLength j;let m:=chunkCount j
    let Pp:=fun i=>expSuccess (h i) (hp i)
    let v:=fun i=>letterVariance (Pp i) (h i)
    ∃Q:Measure (Fin m→CellRow l), IsProbabilityMeasure Q ∧
       MeasurePreserving originalPath Q (blockLaw (fun i:Fin (m*l)=>Pp i.val)) ∧
       MeasurePreserving normalPath Q (normalCells v (m*l)) ∧
       ∀p:ℕ,96≤p→Even p→
         let F:=fun z:Fin m→CellRow l=>runAbs (physicalCellError h hp z) (m*l)
         Integrable (fun z=>(F z)^p) Q ∧
           (∫z,(F z)^p ∂Q)≤slabC p*((fullLength j:ℝ)^((1/2:ℝ)-1/192))^p:=by
  intro l m Pp v
  let k:=costMesh j
  have shape:=true_dyadic_shapes j
  have hl:0<l:=by dsimp only [l,chunkLength];positivity
  have hm:0<m:=by dsimp only [m,chunkCount];positivity
  have S:m*l=fullLength j:=shape.1
  have cb(i:Fin (m*l)):h i.val≤1:=cap i.val (i.isLt.trans_eq S)
  obtain ⟨Q,hQ,I,X,G,R,T⟩:=true_flat_block_coupling h hp m l k shape.2.1 shape.2.2.1 cb
  let _:IsProbabilityMeasure Q:=hQ
  refine ⟨Q,hQ,X,G,?_⟩
  intro p large ev F
  have K1:1≤(k:ℝ):=by dsimp only [k];exact_mod_cast shape.2.1
  have params:=slab_price_inputs j p
  have vb (g:Fin m):
      (∫z,(rowResidual h hp g.val (z g))^2 ∂Q)≤slabV*(k:ℝ)^46:=by
    let loc:=fun i=>h (rowOffset l g i)
    have cap':∀i∈range l,loc i≤1:=fun i hi=>cb (finProdFinEquiv (g,⟨i,mem_range.mp hi⟩))
    have U:=mul_le_mul_of_nonneg_right (chunk_variance_bounds loc (fun _=>hp _) l cap').2 transport_nonneg
    exact (T g).trans ((div_le_div_of_nonneg_right U (sq_nonneg _)).trans params.2.1)
  have H:=simultaneous_prefix_price hm hl h hp cb Q I R p (by omega) ev (k:ℝ) (2^48) slabV
    (slabB p) K1 slabV_nonneg (slabB_nonneg p) params.1 vb params.2.2
  exact ⟨H.1,H.2.trans (slab_max_price j p large)⟩

#print axioms dyadic_original_path
end KiwiLean.R007.BlockApprox
