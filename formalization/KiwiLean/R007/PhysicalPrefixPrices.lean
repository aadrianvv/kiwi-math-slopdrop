import KiwiLean.R007.PhysicalGroupHighMoments
import KiwiLean.R007.PhysicalFlatBlock
/-! Genuine time-prefix moments on a full physical paired row. The
geometric and normal paths may have arbitrary dependence: only their
correct vector marginals, and not a fictitious iid error sequence, are used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R007.Moments KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory

def keepPrefix {E:Type*} {t d:ℕ}(ht:t≤d)(x:Fin d→E):Fin t→E:=fun j=>x (j.castLE ht)
theorem keep_prefix_law {E:Type*} [MeasurableSpace E] {t d:ℕ} (ht:t≤d)
    (ν:Fin d→Measure E) [∀j,IsProbabilityMeasure (ν j)]:
    MeasurePreserving (keepPrefix (E:=E) ht) (Measure.pi ν) (Measure.pi fun j:Fin t=>ν (j.castLE ht)):=by
  let X:=fun (j:Fin d) (x:Fin d→E)=>x j
  have I:iIndepFun X (Measure.pi ν):=iIndepFun_pi (μ:=ν) (X:=fun _ y=>y) (fun _=>measurable_id.aemeasurable)
  have H:HasLaw (keepPrefix (E:=E) ht) (Measure.pi fun j:Fin t=>ν (j.castLE ht)) (Measure.pi ν):=
    (I.precomp (g:=Fin.castLE ht) (Fin.castLE_injective ht)).hasLaw_pi (fun j=>(measurePreserving_eval ν (j.castLE ht)).hasLaw)
  exact H.measurePreserving (Measurable.of_eval (fun j=>measurable_pi_apply (j.castLE ht)))

def coupledPrefix {l:ℕ}(h:ℕ→ℝ) (hp:∀j,0<h j) (g t:ℕ) (ht:t≤l) (z:CellRow l):ℝ:=
  centeredStatistic (fun i:Fin t=>expSuccess (h (rowOffset l g i)) (hp _))
    (fun i=>h (rowOffset l g i)) (keepPrefix ht z.1.2) - rawNormalTotal (keepPrefix ht z.2)

theorem true_row_prefix_price {Ω:Type*} [MeasurableSpace Ω] {Q:Measure Ω} [IsProbabilityMeasure Q]
    (h:ℕ→ℝ) (hp:∀j,0<h j) (g l k:ℕ)(cap:∀i∈range l,h (rowOffset l g i)≤1)
    (kp:2≤k)(ke:Even k) (Z:Ω→CellRow l)
    (HX:MeasurePreserving (fun w=>(Z w).1.2) Q
      (blockLaw (fun i:Fin l=>expSuccess (h (rowOffset l g i.val)) (hp _))))
    (HG:MeasurePreserving (fun w=>(Z w).2) Q
      (normalCells (fun i=>letterVariance (expSuccess (h (rowOffset l g i)) (hp _)) (h (rowOffset l g i))) l))
    (t:ℕ)(ht:t≤l):
    Integrable (fun w=>|coupledPrefix h hp g t ht (Z w)|^k) Q ∧
       (∫w,|coupledPrefix h hp g t ht (Z w)|^k ∂Q)≤residualConst k*(sqrt (l:ℝ))^k:=by
  have c0:0≤residualConst k:=by unfold residualConst prefixMomentConstant normalMoment;positivity
  by_cases zero:t=0
  · subst t
    have e(w:Ω):coupledPrefix h hp g 0 ht (Z w)=0:=by simp [coupledPrefix,centeredStatistic,rawNormalTotal]
    simp_rw [e,abs_zero,zero_pow (show k≠0 by omega),integral_zero]
    exact ⟨integrable_zero _ _ _,mul_nonneg c0 (by positivity)⟩
  let hg:=fun i=>h (rowOffset l g i)
  let pg:=fun i=>expSuccess (hg i) (hp _)
  let vg:=fun i=>letterVariance (pg i) (hg i)
  let X:=fun w=>keepPrefix ht (Z w).1.2
  let G:=fun w=>keepPrefix ht (Z w).2
  have A:MeasurePreserving X Q (blockLaw (fun i:Fin t=>pg i.val)):=
    (keep_prefix_law ht (fun i:Fin l=>geometricMeasure (pg i.val))).comp HX
  have B:MeasurePreserving G Q (normalCells vg t):=
    (keep_prefix_law ht (fun i:Fin l=>gaussianReal 0 (vg i.val))).comp HG
  have H:=true_centered_chunk_prices hg (fun _=>hp _) t k (Nat.pos_of_ne_zero zero)
    (fun i hi=>cap i (range_mono ht hi)) kp ke X G A B
  exact ⟨H.1,H.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (by exact_mod_cast ht)) k) c0)⟩

theorem true_row_centered {Ω:Type*} [MeasurableSpace Ω] {Q:Measure Ω} [IsProbabilityMeasure Q]
    (h:ℕ→ℝ) (hp:∀j,0<h j) (g l:ℕ)(Z:Ω→CellRow l)
    (HX:MeasurePreserving (fun w=>(Z w).1.2) Q
      (blockLaw (fun i:Fin l=>expSuccess (h (rowOffset l g i.val)) (hp _))))
    (HG:MeasurePreserving (fun w=>(Z w).2) Q
      (normalCells (fun i=>letterVariance (expSuccess (h (rowOffset l g i)) (hp _)) (h (rowOffset l g i))) l)):
    Integrable (fun w=>rowResidual h hp g (Z w)) Q ∧ (∫w,rowResidual h hp g (Z w) ∂Q)=0:=by
  let p:=fun (j:Fin l)=>expSuccess (h (rowOffset l g j.val)) (hp _)
  let w:=fun (j:Fin l)=>h (rowOffset l g j.val)
  let a:=fun (j:Fin l) (v:Ω)=>w j*centeredGeo (p j) ((Z v).1.2 j)
  let n:=fun (j:Fin l) (v:Ω)=>(Z v).2 j
  have al(j:Fin l):HasLaw (a j) (letterLaw (p j) (w j)) Q:=
    (hasLaw_map (measurable_of_countable (fun z:ℕ=>w j*centeredGeo (p j) z)).aemeasurable).fun_comp
      ((measurePreserving_eval (fun i:Fin l=>geometricMeasure (p i)) j).comp HX).hasLaw
  have nl(j:Fin l):HasLaw (n j) (gaussianReal 0 (letterVariance (p j) (w j))) Q:=
    ((measurePreserving_eval (fun i:Fin l=>gaussianReal 0 (letterVariance (p i) (w i))) j).comp HG).hasLaw
  have ai(j:Fin l):Integrable (a j) Q:=(al j).integrable_comp (f:=id) (letter_moments (p j) (expSuccess_ne _ _) _).1
  have ni(j:Fin l):Integrable (n j) Q:=(nl j).integrable_comp (f:=id) (normal_letter_moments _).1
  have az(j:Fin l):(∫v,a j v ∂Q)=0:=((al j).integral_comp (f:=id) measurable_id.aestronglyMeasurable).trans
    (letter_moments (p j) (expSuccess_ne _ _) _).2.2.2.1
  have nz(j:Fin l):(∫v,n j v ∂Q)=0:=((nl j).integral_comp (f:=id) measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal
  have aa:=integrable_finsetSum univ (fun j _=>ai j)
  have nn:=integrable_finsetSum univ (fun j _=>ni j)
  change Integrable (fun v=>(∑j,a j v)-∑j,n j v) Q ∧ (∫v,(∑j,a j v)-∑j,n j v ∂Q)=0
  refine ⟨aa.sub nn,?_⟩
  rw [integral_sub aa nn,integral_finsetSum _ (fun j _=>ai j),integral_finsetSum _ (fun j _=>ni j)]
  simp only [az,nz,Finset.sum_const_zero,sub_zero]

#print axioms true_row_prefix_price
#print axioms true_row_centered
end KiwiLean.R007.BlockFourier
