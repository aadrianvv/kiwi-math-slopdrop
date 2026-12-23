import KiwiLean.S0012.FlowAmplification
import KiwiLean.S0012.ConsistentSplitTransfer

/-! The exact Borel map dropping a finite prefix. A cylinder intersected
with a genuine descendant event is thus a type-correct boundary event,
to which consistency applies literally, not only to cylinders. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def tailRay (k : ℕ) (x : BoundaryRay) : BoundaryRay := ⟨fun i=>x.seq (k+i)⟩

theorem measurable_ray_coord (i : ℕ) : Measurable (fun x : BoundaryRay=>x.seq i) := by
  let f:=fun v : Address=>v[i]?.getD 0
  have H (x : BoundaryRay) : f (rayPrefix x.seq (i+1))=x.seq i := by
    change ((List.ofFn (fun j : Fin (i+1)=>x.seq j.val))[i]?).getD 0=x.seq i
    rw [List.getElem?_ofFn,dite_eq_left (Nat.lt_succ_self i)];rfl
  have he : (fun x : BoundaryRay=>f (rayPrefix x.seq (i+1)))=(fun x=>x.seq i) := funext H
  rw [←he];exact (measurable_of_countable f).comp (measurable_boundary_prefix (i+1))

theorem measurable_tailRay (k : ℕ) : Measurable (tailRay k) :=
  continuous_boundary_mk.measurable.comp (measurable_pi_iff.mpr (fun i=>measurable_ray_coord (k+i)))

@[simp] theorem tail_prepend (v : Address) (x : BoundaryRay) : tailRay v.length (prependRay v x)=x := by
  cases x with
  | mk x=>apply congrArg BoundaryRay.mk;funext i;exact prependRay_tail v ⟨x⟩ i

def afterCone (v : Address) (E : Set BoundaryRay) := tailRay v.length ⁻¹' E ∩ addressCone v

theorem measurable_afterCone (v : Address) {E : Set BoundaryRay} (h : MeasurableSet E) : MeasurableSet (afterCone v E) :=
  ((measurable_tailRay _) h).inter (measurable_addressCone v)

theorem prepend_preimage_afterCone (v : Address) (E : Set BoundaryRay) : prependRay v ⁻¹' afterCone v E=E := by
  ext x
  change (tailRay v.length (prependRay v x)∈E ∧ rayPrefix (prependRay v x).seq v.length=v) ↔ x∈E
  simp only [tail_prepend,prependRay_prefix,and_true]

theorem consistent_afterCone (M : Tree→Measure BoundaryRay) (T : Tree) (v : Address)
    {E : Set BoundaryRay} (hE : MeasurableSet E)
    (hC : ∀ B,MeasurableSet B→M T (B∩addressCone v)=M T (addressCone v)*M (below T v) (prependRay v ⁻¹' B)) :
    M T (afterCone v E)=M T (addressCone v)*M (below T v) E := by
  have H:=hC (tailRay v.length ⁻¹' E) ((measurable_tailRay _) hE)
  have he : prependRay v ⁻¹' (tailRay v.length ⁻¹' E)=E := by ext x;change tailRay v.length (prependRay v x)∈E ↔ x∈E;rw [tail_prepend]
  simpa only [afterCone,he] using H

theorem seq_eq_prepend_tail {v : Address} {x : BoundaryRay} (h : x∈addressCone v) :
    prependRay v (tailRay v.length x)=x := by
  cases x with
  | mk x=>
    apply congrArg BoundaryRay.mk;funext i
    by_cases hi : i<v.length
    · change rayPrefix x v.length=v at h
      have hh:=congrArg (fun w : Address=>w[i]?) h
      simpa only [prependRay,hi,dite_eq_left,rayPrefix,List.getElem?_ofFn,List.getElem?_eq_getElem hi,Option.some_inj] using hh.symm
    · simp [prependRay,hi,tailRay,Nat.add_sub_of_le (Nat.le_of_not_gt hi)]

#print axioms consistent_afterCone
#print axioms seq_eq_prepend_tail
end
end KiwiLean.S0012
