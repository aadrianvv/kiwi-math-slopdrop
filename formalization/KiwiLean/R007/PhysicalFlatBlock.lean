import KiwiLean.R007.PhysicalCellVector
import KiwiLean.R007.HeterogeneousRowLaw
/-! Product construction on all the actual (nonidentically distributed)
chunks of one dyadic block: exact complete geometric and Gaussian marginal
vectors, and the per-chunk sum-error estimates hold on the same space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory

abbrev CellRow (l:ℕ):= (ℝ×(Fin l→ℕ))×(Fin l→ℝ)
def rowOffset (l g j:ℕ) := j + l*g
def originalPath {m l:ℕ} (w:Fin m→CellRow l) (j:Fin (m*l)):ℕ:= (w j.divNat).1.2 j.modNat
def normalPath {m l:ℕ} (w:Fin m→CellRow l) (j:Fin (m*l)):ℝ:= (w j.divNat).2 j.modNat

def rowResidual {l:ℕ} (h:ℕ→ℝ) (hp:∀j,0<h j) (g:ℕ) (z:CellRow l):ℝ:=
  centeredStatistic (fun i:Fin l=>expSuccess (h (rowOffset l g i)) (hp _))
    (fun i=>h (rowOffset l g i)) z.1.2 - rawNormalTotal z.2
theorem rowResidual_meas {l:ℕ} (h:ℕ→ℝ) (hp:∀j,0<h j) (g:ℕ):
    Measurable (@rowResidual l h hp g):=by
  have a:Measurable (centeredStatistic (fun i:Fin l=>expSuccess (h (rowOffset l g i)) (hp _))
      (fun i=>h (rowOffset l g i))):=measurable_of_countable _
  have b:Measurable (@rawNormalTotal l):=by unfold rawNormalTotal;fun_prop
  exact (a.comp (measurable_snd.comp measurable_fst)).sub (b.comp measurable_snd)

theorem true_flat_block_coupling (h:ℕ→ℝ) (hp:∀j,0<h j) (m l K:ℕ) (kp:0<K)
    (size:K^48≤l) (cap:∀i:Fin (m*l),h i.val≤1):
    let p:=fun j=>expSuccess (h j) (hp j)
    let v:=fun j=>letterVariance (p j) (h j)
    ∃P:Measure (Fin m→CellRow l),IsProbabilityMeasure P ∧
      iIndepFun (fun (g:Fin m) (w:Fin m→CellRow l)=>w g) P ∧
      MeasurePreserving originalPath P (blockLaw (fun i:Fin (m*l)=>p i.val)) ∧
      MeasurePreserving normalPath P (normalCells v (m*l)) ∧
      (∀g:Fin m, MeasurePreserving (fun w:Fin m→CellRow l=>(w g).1.2) P
           (blockLaw (fun i:Fin l=>p (rowOffset l g.val i.val))) ∧
         MeasurePreserving (fun w:Fin m→CellRow l=>(w g).2) P
           (normalCells (fun i=>v (rowOffset l g.val i)) l)) ∧
      ∀g:Fin m, (∫w,(rowResidual h hp g.val (w g))^2 ∂P) ≤
        chunkVariance (fun j=>h (rowOffset l g.val j)) (fun _=>hp _) l * transportConstant/(K:ℝ)^2:=by
  intro p v
  let hg:=fun (g:Fin m) j=>h (rowOffset l g.val j)
  have cut (g:Fin m)(j:ℕ) (hj:j∈range l):hg g j≤1:=
    cap (finProdFinEquiv (g,⟨j,mem_range.mp hj⟩))
  have C:=fun g:Fin m=>true_cell_vector_coupling (hg g) (fun _=>hp _) l K kp size (cut g)
  choose Q qP qX qG qB using C
  let (g:Fin m):IsProbabilityMeasure (Q g):=qP g
  let P:=Measure.pi Q
  let Y:=fun (g:Fin m) (w:Fin m→CellRow l)=>w g
  have I:iIndepFun Y P:=iIndepFun_pi (μ:=Q) (X:=fun _ z=>z) (fun _=>measurable_id.aemeasurable)
  have law(g:Fin m):HasLaw (Y g) (Q g) P:=(measurePreserving_eval Q g).hasLaw
  let F:=fun (_:Fin m) (z:CellRow l)=>z.1.2
  let G:=fun (_:Fin m) (z:CellRow l)=>z.2
  have raw:=actual_blocks_flatten Q Y law I F (fun i:Fin (m*l)=>geometricMeasure (p i.val)) qX
  have normals:=actual_blocks_flatten Q Y law I G (fun i:Fin (m*l)=>gaussianReal 0 (v i.val)) qG
  refine ⟨P,inferInstance,I,raw.measurePreserving ?_,normals.measurePreserving ?_,?_ ,?_⟩
  · exact Measurable.of_eval (fun j:Fin (m*l)=>(measurable_pi_apply j.modNat).comp
      (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply j.divNat))))
  · exact Measurable.of_eval (fun j:Fin (m*l)=>(measurable_pi_apply j.modNat).comp
      (measurable_snd.comp (measurable_pi_apply j.divNat)))
  · exact fun g=>⟨(qX g).comp (measurePreserving_eval Q g),(qG g).comp (measurePreserving_eval Q g)⟩
  · intro g
    have H: (∫w,(rowResidual h hp g.val (w g))^2 ∂P)=∫z:CellRow l,(rowResidual h hp g.val z)^2 ∂Q g:=
      (law g).integral_comp (f:=fun z:CellRow l=>(rowResidual h hp g.val z)^2)
        ((rowResidual_meas h hp g.val).pow_const 2).aestronglyMeasurable
    exact H.le.trans (qB g)

#print axioms true_flat_block_coupling
end KiwiLean.R007.BlockFourier
