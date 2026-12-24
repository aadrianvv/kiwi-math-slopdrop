import KiwiLean.R033.VectorObservationLift
import KiwiLean.P4b.FBMQuarterLaw
/-! Attach a genuine Brownian path through the complete coupled
Gaussian mesh, without changing the existing law of any coefficients or
declaring the two sides of the coupling independent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology

def cellIncrements (n:ℕ)(v:C(I,ℝ))(j:Fin n):ℝ:=
  v (rescale (n:ℝ) ((j.val:ℝ)+1))-v (rescale (n:ℝ) (j.val:ℝ))
theorem cellIncrements_meas (n:ℕ):Measurable (cellIncrements n):=
  Measurable.of_eval (fun _=>(ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))

theorem brownian_cell_law (F:FBM (1/2)) {n:ℕ}(hn:0<n):
    MeasurePreserving (cellIncrements n) (F.μ.map (F.block (n:ℝ))) (Measure.pi (fun _:Fin n=>gaussianReal 0 1)):=by
  let N:=gaussianReal 0 1
  let τ:=fun j:ℕ=>(j:NNReal)
  let a:=fun (j:ℕ) (w:F.Ω)=>F.B ((j:ℝ)+1) w-F.B (j:ℝ) w
  have ind:iIndepFun a F.μ:=by
    have H:=F.brownian.toIsPreBrownianReal.hasIndepIncrements.nat (t:=τ) (fun _ _ h=>by dsimp only [τ];exact_mod_cast h)
    change iIndepFun (fun (j:ℕ) (w:F.Ω)=>F.B ((τ (j+1):NNReal):ℝ) w-F.B ((τ j:NNReal):ℝ) w) F.μ at H
    simpa [a,τ] using H
  have one(j:ℕ):nndist ((j:ℝ)+1) (j:ℝ)=1:=by
    apply NNReal.eq
    rw [coe_nndist,Real.dist_eq]
    simp
  have law(j:ℕ):HasLaw (a j) N F.μ:=by
    have h:=F.brownian.toIsPreBrownianReal.hasLaw_sub ((j:NNReal)+1) (j:NNReal)
    change HasLaw (fun w:F.Ω=>F.B (((j:NNReal)+1):ℝ) w-F.B ((j:NNReal):ℝ) w)
      (gaussianReal 0 (nndist (((j:NNReal)+1):ℝ) ((j:NNReal):ℝ))) F.μ at h
    simpa only [a,N,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one,one] using h
  have J:HasLaw (fun w:F.Ω=>fun i:Fin n=>a i.val w) (Measure.pi (fun _:Fin n=>N)) F.μ:=
    (ind.precomp (g:=fun j:Fin n=>j.val) Fin.val_injective).hasLaw_pi (fun j=>law j.val)
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have eq:cellIncrements n ∘ F.block (n:ℝ)=fun w:F.Ω=>fun j:Fin n=>a j.val w:=by
    funext w j
    have js:(j.val:ℝ)+1≤n:=by exact_mod_cast (show j.val+1≤n from j.isLt)
    have jl:(j.val:ℝ)≤n:=by linarith
    change F.block (n:ℝ) w (rescale n ((j.val:ℝ)+1))-F.block n w (rescale n (j.val:ℝ))=_
    rw [F.block_rescale np (by positivity) js,F.block_rescale np (by positivity) jl]
  refine ⟨cellIncrements_meas n,?_⟩
  rw [Measure.map_map (cellIncrements_meas n) (F.block_measurable _),eq]
  exact J.map_eq

theorem brownian_mesh_lift (F:FBM (1/2)) {n:ℕ}(hn:0<n) {Ω:Type*} [MeasurableSpace Ω]
    (P:Measure Ω) [IsProbabilityMeasure P] (G:Ω→Fin n→ℝ)
    (law:MeasurePreserving G P (Measure.pi (fun _:Fin n=>gaussianReal 0 1))):
    ∃Q:Measure (Ω×C(I,ℝ)),IsProbabilityMeasure Q ∧ MeasurePreserving Prod.fst Q P ∧
       MeasurePreserving Prod.snd Q (F.μ.map (F.block (n:ℝ))) ∧ ∀ᵐ z ∂Q,cellIncrements n z.2=G z.1:=by
  let _ : IsProbabilityMeasure (F.μ.map (F.block (n:ℝ))):=(Measure.isProbabilityMeasure_map_iff (F.block_measurable _).aemeasurable).mpr inferInstance
  have L:=brownian_cell_law F hn
  exact lift_vector_observations P (F.μ.map (F.block n)) G (cellIncrements n) law.measurable L.measurable
    (law.map_eq.trans L.map_eq.symm)
#print axioms brownian_cell_law
#print axioms brownian_mesh_lift
end KiwiLean.R033
