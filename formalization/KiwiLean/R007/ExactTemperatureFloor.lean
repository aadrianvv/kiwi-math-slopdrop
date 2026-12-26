import KiwiLean.R007.ActualAreaPrice
import KiwiLean.R007.HistogramLaws
/-! An original all-cut price is never smaller than an inverse polynomial
on d=O(M). A crude tail bound suffices: after discarding all geometric
inventories of height ≥L the area has a deterministic polynomial cap.
No local limit, asymptotic signature or conditioned concentration enters. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Bump
open MeasureTheory ProbabilityTheory Filter Real BlockFourier Finset Set
open scoped ENNReal NNReal Classical

def accepted (d:ℕ) : Set (ArrayPair d) := {v | gapTests (fun _=>0) ⟨d,v⟩}

theorem finite_floor (q:Tilt) (K d:ℕ) :
    (pairLaw q d).real {v|sizeOfArrays d v≤K} ≤ (1+(K:ℝ))^2*(pairLaw q d).real (accepted d) := by
  let μ:=pairLaw q d
  let F:=fun n:Fin (K+1)=>sizeFiber n.val d
  have E : {v|sizeOfArrays d v≤K} = ⋃n,F n := by
    ext z;rw [mem_iUnion]
    exact ⟨fun h=>⟨⟨sizeOfArrays d z,by change sizeOfArrays d z ≤ K at h;omega⟩,rfl⟩,
      fun ⟨j,h⟩=>by change sizeOfArrays d z=j.val at h;change sizeOfArrays d z≤K;omega⟩
  have sub (n:ℕ) : eventAt n d Prior ⊆ accepted d := by rintro _ ⟨v,rfl⟩;exact v.property
  have C (n:Fin (K+1)) : μ.real (F n) ≤ (1+K)*μ.real (accepted d) := by
    apply (fiber_conjugate_price q n d).trans
    apply mul_le_mul _ (measureReal_mono (sub n)) measureReal_nonneg (by positivity)
    exact_mod_cast (show 1+n.val≤1+K by omega)
  rw [E]
  apply (measureReal_iUnion_fintype_le F).trans ((sum_le_sum (fun n _=>C n)).trans_eq ?_)
  simp;ring

theorem finite_floor_at_temperature {M:ℝ} (p:0<M) (d L:ℕ) :
    let q:=expTilt M p
    let K:ℕ:=d^2+2*(d*(d*L))
    1-2*(d:ℝ)*exp (-(L:ℝ)/M) ≤
      (1+(K:ℝ))^2*(pairLaw q d).real (accepted d) := by
  intro q K
  let W:=wingLaw q d
  let μ:=pairLaw q d
  let bad:Set (Fin d→ℕ):= {z | ∃i,L≤z i}
  have T (i:Fin d) : W.real {z|L≤z i} ≤ exp (-(L:ℝ)/M) := by
    have H:=geometric_exp_tail M p i.val L
    have P:MeasurePreserving (Function.eval i) W (geometricMeasure (geomSuccess q i.val)) :=
      ⟨measurable_pi_apply _,wing_marginal q i⟩
    rw [show {z:Fin d→ℕ | L≤z i}= Function.eval i ⁻¹' Ici L by rfl,measureReal_def,
      P.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,←measureReal_def]
    change (geometricMeasure (geomSuccess (expTilt M p) i.val)).real (Ici L)≤_
    rw [H,exp_le_exp];gcongr; nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) (Nat.cast_nonneg (α:=ℝ) L)]
  have B : W.real bad ≤ (d:ℝ)*exp (-(L:ℝ)/M) := by
    rw [show bad=⋃i:Fin d,{z | L≤z i} by ext z;simp [bad]]
    apply (measureReal_iUnion_fintype_le _).trans ((sum_le_sum (fun i _=>T i)).trans_eq ?_)
    simp
  have bm:MeasurableSet bad:=(Set.to_countable _).measurableSet
  have P₁:MeasurePreserving (Prod.fst:ArrayPair d→Fin d→ℕ) μ W:=measurePreserving_fst
  have P₂:MeasurePreserving (Prod.snd:ArrayPair d→Fin d→ℕ) μ W:=measurePreserving_snd
  have badmass : μ.real (Prod.fst ⁻¹' bad∪Prod.snd ⁻¹' bad) ≤ 2*(d:ℝ)*exp (-(L:ℝ)/M) := by
    apply (measureReal_union_le _ _).trans
    have h1:=congrArg ENNReal.toReal (P₁.measure_preimage bm.nullMeasurableSet)
    have h2:=congrArg ENNReal.toReal (P₂.measure_preimage bm.nullMeasurableSet)
    change μ.real (Prod.fst ⁻¹' bad)=W.real bad at h1
    change μ.real (Prod.snd ⁻¹' bad)=W.real bad at h2
    rw [h1,h2];linarith only [B]
  have low {x:Fin d→ℕ} (h:x∉bad):arrayMass x≤d*(d*L) := by
    have lb(i:Fin d):x i≤L:=by by_contra! h'; exact h ⟨i,h'.le⟩
    unfold arrayMass
    exact (sum_le_sum (fun i _=>(Nat.mul_le_mul (Nat.succ_le_of_lt i.isLt) (lb i)))).trans_eq (by simp)
  have incl : (Prod.fst ⁻¹' bad∪Prod.snd ⁻¹' bad)ᶜ ⊆ {v:ArrayPair d|sizeOfArrays d v≤K} := by
    intro v h
    change ¬(v.1∈bad ∨ v.2∈bad) at h
    have a:=low (not_or.mp h).1
    have b:=low (not_or.mp h).2
    change d^2+arrayMass v.1+arrayMass v.2≤d^2+2*(d*(d*L))
    omega
  have C:=measureReal_mono (μ:=μ) incl
  rw [measureReal_compl (bm.preimage measurable_fst |>.union (bm.preimage measurable_snd)),probReal_univ] at C
  exact (by linarith only [badmass,C] : 1-2*(d:ℝ)*exp (-(L:ℝ)/M)≤μ.real {v|sizeOfArrays d v≤K}).trans
    (finite_floor q K d)

#print axioms finite_floor_at_temperature
end KiwiLean.R007.Switch.Bump
