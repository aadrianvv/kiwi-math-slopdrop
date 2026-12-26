import KiwiLean.R033.DyadicOriginalPath
/-! The couplings can be selected once for every dyadic index, including
the finitely many untruncated small blocks. Their law does not depend on
the target polynomial degree. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
theorem all_index_budget {V:ℕ→Type*} (B:∀i,V i→Prop)(cost:∀i,V i→ℝ)(w:ℕ→ℝ)
    (wp:∀i,0<w i)(nonempty:∀i,∃v,B i v){C:ℝ}(cp:0<C)
    (event:∀ᶠi:ℕ in atTop,∃v,B i v ∧ cost i v≤C*w i):
    ∃A:ℝ,0<A ∧ ∀i,∃v,B i v ∧ cost i v≤A*w i:=by
  obtain ⟨N,hn⟩:=eventually_atTop.1 event
  choose v hv using nonempty
  let r:=fun i=>|cost i (v i)/w i|
  have r0(i):0≤r i:=abs_nonneg _
  let M:=∑i∈range N,r i
  have m0:0≤M:=Finset.sum_nonneg (fun i _=>r0 i)
  refine ⟨C+M,by linarith,?_⟩
  intro i
  by_cases hi : N ≤ i
  · obtain ⟨x,b,c⟩:=hn i hi
    exact ⟨x,b,c.trans (mul_le_mul_of_nonneg_right (by linarith only [m0]:C≤C+M) (wp i).le)⟩
  · have ri:r i≤M:=Finset.single_le_sum (f:=r) (fun j _=>r0 j) (Finset.mem_range.mpr (lt_of_not_ge hi))
    have R:cost i (v i)/w i≤M:=(le_abs_self _).trans ri
    exact ⟨v i,hv i,((div_le_iff₀ (wp i)).mp R).trans (mul_le_mul_of_nonneg_right (by linarith only [cp]:M≤C+M) (wp i).le)⟩

theorem all_dyadic_original_paths (ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    {γ:ℝ}(hg:0<γ)(mom:Integrable (momentLoad (fun x:ℝ=>x) γ) ν):
    ∃C:ℝ,0<C ∧ ∀i:ℕ,∃P:Measure (PairPaths (2^i)), IsProbabilityMeasure P ∧
       MeasurePreserving Prod.fst P (Measure.pi (fun _:Fin (2^i)=>ν)) ∧
       MeasurePreserving Prod.snd P (Measure.pi (fun _:Fin (2^i)=>gaussianReal 0 1)) ∧
       (∫v,pathLoss v ∂P) ≤ C*(2:ℝ)^i/((i:ℝ)+1)^γ:=by
  let raw:=fun i:ℕ=>Measure.pi (fun _:Fin (2^i)=>ν)
  let nor:=fun i:ℕ=>Measure.pi (fun _:Fin (2^i)=>gaussianReal 0 1)
  let B:=fun (i:ℕ)(v:Measure (PairPaths (2^i)))=>IsProbabilityMeasure v ∧
       MeasurePreserving Prod.fst v (raw i) ∧ MeasurePreserving Prod.snd v (nor i)
  let I:=fun (i:ℕ)(v:Measure (PairPaths (2^i)))=>∫x,pathLoss x ∂v
  let w:=fun i:ℕ=>(2:ℝ)^i/((i:ℝ)+1)^γ
  have nonempty(i):∃v,B i v:=by
    let _ : IsProbabilityMeasure (raw i):=by dsimp only [raw];infer_instance
    let _ : IsProbabilityMeasure (nor i):=by dsimp only [nor];infer_instance
    have p : IsProbabilityMeasure (Measure.prod (raw i) (nor i)):=Measure.prod.instIsProbabilityMeasure (raw i) (nor i)
    exact ⟨(raw i).prod (nor i),p,measurePreserving_fst,measurePreserving_snd⟩
  obtain ⟨C,c0,J⟩:=dyadic_original_path ν H H0 H2 hg mom
  have j:∀ᶠi:ℕ in atTop,∃v,B i v ∧ I i v≤C*w i:=by
    filter_upwards [J] with i hi
    obtain ⟨v,hv,rv,nv,cv⟩:=hi
    refine ⟨v,⟨hv,rv,nv⟩,?_⟩
    simpa only [I,w,mul_div_assoc] using cv
  obtain ⟨A,a0,all⟩:=all_index_budget B I w (fun i=>div_pos (by positivity) (rpow_pos_of_pos (by positivity) _)) nonempty c0 j
  refine ⟨A,a0,?_⟩
  intro i
  obtain ⟨v,⟨hv,rv,nv⟩,cv⟩:=all i
  exact ⟨v,hv,rv,nv,by simpa only [I,w,mul_div_assoc] using cv⟩
#print axioms all_dyadic_original_paths
end KiwiLean.R033
