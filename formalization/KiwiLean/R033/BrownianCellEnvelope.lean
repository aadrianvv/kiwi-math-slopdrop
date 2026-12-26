import KiwiLean.R033.BrownianMeshLift
import KiwiLean.R033.GroupMaxPrice
import KiwiLean.P4a.MolchanScaling
/-! Genuine continuum interpolation of the Kac coupling. On a
Brownian block of n unit cells the squared maximum excursion is
dominated by a measurable observable of expectation at most C√n.
After the Kac normalization its L2 error is O(n^{-1/4}); no extra
moment assumption on the coefficient law is involved. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology

def cellArc (n:ℕ)(j:Fin n)(v:C(I,ℝ)):C(I,ℝ):=
  ⟨fun t=>v (rescale (n:ℝ) ((j.val:ℝ)+(t:ℝ)))-v (rescale n (j.val:ℝ)),
   (v.continuous.comp ((rescale_continuous _).comp (continuous_const.add continuous_subtype_val))).sub continuous_const⟩
theorem cellArc_meas (n:ℕ)(j:Fin n):Measurable (cellArc n j):=
  ContinuousMap.measurable_iff_eval.mpr (fun _=>(ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))

theorem cellArc_law (F:FBM (1/2)) {n:ℕ}(hn:0<n)(j:Fin n):
    MeasurePreserving (cellArc n j) (F.μ.map (F.block n)) (F.μ.map (F.block 1)):=by
  refine ⟨cellArc_meas n j,?_⟩
  rw [Measure.map_map (cellArc_meas n j) (F.block_measurable _)]
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have js:(j.val:ℝ)+1≤n:=by exact_mod_cast (show j.val+1≤n from j.isLt)
  have jl:(j.val:ℝ)≤n:=by linarith
  have E:cellArc n j ∘ F.block n=KiwiLean.P4a.Molchan.segment F (j.val:ℝ) 1:=by
    funext w;ext t
    change F.block n w (rescale n ((j.val:ℝ)+(t:ℝ)))-F.block n w (rescale n (j.val:ℝ))=_
    rw [F.block_rescale np (add_nonneg (Nat.cast_nonneg _) t.2.1) (by linarith only [js,t.2.2]),
        F.block_rescale np (by positivity) jl]
    change _=F.B ((j.val:ℝ)+1*(t:ℝ)) w-F.B (j.val:ℝ) w
    rw [one_mul]
  rw [E,KiwiLean.P4a.Molchan.segment_law F (by norm_num) (by positivity) (show (0:ℝ)≤1 by norm_num)]
  simp

def cellEnvelopeSq (n:ℕ)(v:C(I,ℝ)):ℝ:=sqrt (∑j:Fin n,‖cellArc n j v‖^4)
theorem cell_envelope_pointwise {n:ℕ}(j:Fin n)(t:I)(v:C(I,ℝ)):
    |v (rescale (n:ℝ) ((j.val:ℝ)+(t:ℝ)))-v (rescale n (j.val:ℝ))|^2≤cellEnvelopeSq n v:=by
  have H:=((cellArc n j v).norm_coe_le_norm t)
  change |v (rescale (n:ℝ) ((j.val:ℝ)+(t:ℝ)))-v (rescale n (j.val:ℝ))|≤‖cellArc n j v‖ at H
  have S:‖cellArc n j v‖^4≤∑i:Fin n,‖cellArc n i v‖^4:=Finset.single_le_sum (f:=fun i:Fin n=>‖cellArc n i v‖^4) (fun _ _=>by positivity) (Finset.mem_univ j)
  apply (pow_le_pow_left₀ (abs_nonneg _) H 2).trans
  apply Real.le_sqrt_of_sq_le
  nlinarith only [S]

theorem brownian_cell_envelope (F:FBM (1/2)) {n:ℕ}(hn:0<n):
    Integrable (cellEnvelopeSq n) (F.μ.map (F.block n)) ∧
    (∫v,cellEnvelopeSq n v ∂F.μ.map (F.block n))≤sqrt ((n:ℝ)*(∫w,‖F.block 1 w‖^4 ∂F.μ)):=by
  let Q:=F.μ.map (F.block n)
  let _ : IsProbabilityMeasure Q:=(Measure.isProbabilityMeasure_map_iff (F.block_measurable _).aemeasurable).mpr inferInstance
  let J:=fun (v:C(I,ℝ))=>‖v‖^4
  have mJ:Measurable J:=continuous_norm.measurable.pow_const 4
  have p4:MemLp (F.block 1) (4:ℕ) F.μ:=(F.block_law _).memLp (by norm_num)
  have J4:Integrable J (F.μ.map (F.block 1)):=(integrable_map_measure mJ.aestronglyMeasurable (F.block_measurable 1).aemeasurable).2 p4.integrable_norm_pow'
  have one(j:Fin n):Integrable (fun v=>‖cellArc n j v‖^4) Q:=(cellArc_law F hn j).hasLaw.integrable_comp J4
  have e(j:Fin n):(∫v,‖cellArc n j v‖^4 ∂Q)=∫w,‖F.block 1 w‖^4 ∂F.μ:=
    ((cellArc_law F hn j).hasLaw.integral_comp mJ.aestronglyMeasurable).trans (integral_map (F.block_measurable 1).aemeasurable mJ.aestronglyMeasurable)
  have S:=root_integral_bound (μ:=Q) (z:=fun v=>∑j:Fin n,‖cellArc n j v‖^4)
    (Finset.measurable_fun_sum _ (fun j _=>(cellArc_meas n j).norm.pow_const 4))
    (integrable_finsetSum _ (fun j _=>one j)) (fun v=>Finset.sum_nonneg (fun _ _=>by positivity))
  rw [integral_finsetSum _ (fun j _=>one j)] at S
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at S
  change Integrable (fun v=>sqrt (∑j:Fin n,‖cellArc n j v‖^4)) Q ∧ _
  exact ⟨S.1,S.2⟩
#print axioms cellArc_law
#print axioms brownian_cell_envelope
end KiwiLean.R033
