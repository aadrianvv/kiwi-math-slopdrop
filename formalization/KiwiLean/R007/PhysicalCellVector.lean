import KiwiLean.R007.PhysicalChunkCoupling
/-! Genuine finite Gaussian *paths*, rather than a single normal input
by hypothesis. The complete independent normal coordinate vector has
the same physical cell variances as the complete independent count
vector. Their raw group sums are coupled at polynomial mean-square cost. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory

def normalCells (v:ℕ→NNReal) (d:ℕ):Measure (Fin d→ℝ):=Measure.pi fun j:Fin d=>gaussianReal 0 (v j.val)
instance (v:ℕ→NNReal) (d:ℕ):IsProbabilityMeasure (normalCells v d):=by unfold normalCells;infer_instance
def rawNormalTotal {d:ℕ} (x:Fin d→ℝ):ℝ:=∑i,x i
theorem gaussian_cells_total (v:ℕ→NNReal) (d:ℕ):
    HasLaw rawNormalTotal (gaussianReal 0 (∑j∈range d,v j)) (normalCells v d):=by
  let G:=fun j:Fin d=>gaussianReal 0 (v j.val)
  let X:=fun (j:Fin d)=>(Function.eval j : (Fin d→ℝ)→ℝ)
  have I:iIndepFun X (normalCells v d):=iIndepFun_pi (μ:=G) (X:=fun _ (z:ℝ)=>z) (fun _=>measurable_id.aemeasurable)
  have H (j:Fin d):HasLaw (X j) (G j) (normalCells v d):=(measurePreserving_eval G j).hasLaw
  have K:=finite_mixed_sum_law X (fun j=>gaussianReal 0 (v j)) I (fun i=>measurable_pi_apply i) H
  rw [gaussian_array_total] at K
  apply K.congr;filter_upwards with x
  simp only [Finset.sum_apply,rawNormalTotal,X,Function.eval]

theorem standardized_cells (v:ℕ→NNReal) (d:ℕ)
    (V:ℝ)(P:0<V)(same:((∑j∈range d,v j:NNReal):ℝ)=V):
    MeasurePreserving (fun x:Fin d→ℝ=>rawNormalTotal x/sqrt V) (normalCells v d) (gaussianReal 0 1):=by
  have H:=gaussianReal_div_const (gaussian_cells_total v d) (sqrt V)
  have S:(∑j∈range d,v j)/NNReal.mk ((sqrt V)^2) (sq_nonneg _)=1:=by
    apply NNReal.coe_injective
    change ((∑j∈range d,v j:NNReal):ℝ)/(sqrt V)^2=1
    rw [same,Real.sq_sqrt P.le,div_self P.ne']
  rw [S,zero_div] at H
  exact H.measurePreserving (by unfold rawNormalTotal;fun_prop)

theorem true_cell_vector_coupling (h:ℕ→ℝ) (hp:∀j,0<h j) (d k:ℕ) (kp:0<k)
    (large:k^48≤d) (cap:∀i∈range d,h i≤1):
    let p:=fun j=>expSuccess (h j) (hp j)
    let v:=fun j=>letterVariance (p j) (h j)
    let V:=chunkVariance h hp d
    let raw:=centeredStatistic (fun j:Fin d=>p j.val) (fun j=>h j.val)
    ∃Q:Measure ((ℝ×(Fin d→ℕ))×(Fin d→ℝ)),IsProbabilityMeasure Q ∧
      MeasurePreserving (fun z:((ℝ×(Fin d→ℕ))×(Fin d→ℝ))=>z.1.2) Q (blockLaw (fun i:Fin d=>p i.val)) ∧
      MeasurePreserving Prod.snd Q (normalCells v d) ∧
      (∫z,(raw z.1.2-rawNormalTotal z.2)^2 ∂Q)≤ V*transportConstant/(k:ℝ)^2:=by
  intro p v V raw
  have dp:0<d:=(Nat.pow_pos kp).trans_le large
  have VP:0<V:=(mul_pos (by exact_mod_cast dp : 0<(d:ℝ)) (Real.exp_pos _)).trans_le (chunk_variance_bounds h hp d cap).1
  let s:=sqrt V
  have sp:0<s:=Real.sqrt_pos.mpr VP
  let g:=fun x:Fin d→ℝ=>rawNormalTotal x/s
  have M:MeasurePreserving g (normalCells v d) (gaussianReal 0 1):=standardized_cells v d V VP (by simp [v,p,V,chunkVariance])
  obtain ⟨Q,hQ,H,J,B⟩:=physical_chunk_coupling h hp d k kp large cap _ g M
  refine ⟨Q,hQ,H,J,?_⟩
  let f:=centeredStatistic (fun i:Fin d=>p i.val) (fun i=>h i.val/s)
  have F(x:Fin d→ℕ):f x=raw x/s:=by
    dsimp [f,raw,centeredStatistic];rw [Finset.sum_div];apply sum_congr rfl;intro j _;ring
  have E(z:(ℝ×(Fin d→ℕ))×(Fin d→ℝ)):
      (raw z.1.2-rawNormalTotal z.2)^2=V*(f z.1.2-g z.2)^2:=by
    rw [F];change _=V*(raw z.1.2/s-rawNormalTotal z.2/s)^2
    rw [←show s^2=V from Real.sq_sqrt VP.le];field_simp [sp.ne']
  simp_rw [E];rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left B VP.le).trans_eq (by ring)
#print axioms standardized_cells
#print axioms true_cell_vector_coupling
end KiwiLean.R007.BlockFourier
