module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignColorMap
public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignColorQuotient

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical
variable {E : Type*} [DecidableEq E]

theorem fiberBasis_insert_no_mem {F : Finset E → Finset E → Prop} {J S : Finset E} {e : E}
    (T : FiberBasis F (insert e J) S) : e∉T.val :=
  fun h=>((Finset.mem_sdiff.mp (T.property.1 h)).2) (Finset.mem_insert_self _ _)

def fiberLift0 {F : Finset E → Finset E → Prop} {J S : Finset E} {e : E} (he : e ∈ S)
    (T : FiberBasis F (insert e J) S) : FiberBasis F J S :=
  ⟨T.val, fun i hi => by
      obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp (T.property.1 hi)
      exact Finset.mem_sdiff.mpr ⟨hs,fun hJ=>hn (Finset.mem_insert_of_mem hJ)⟩,
    ((liveFiber_insert_iff F J S T.val he).mp T.property.2).1⟩

def fiberLift1 {F : Finset E → Finset E → Prop} {J S : Finset E} {e : E}
    (he : e ∈ S) (hj : e ∉ J)
    (T : FiberBasis F (insert e J) S) : FiberBasis F J S :=
  ⟨insert e T.val, Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨he,hj⟩,(fiberLift0 he T).property.1⟩,
    ((liveFiber_insert_iff F J S T.val he).mp T.property.2).2⟩

theorem fiberLift0_ne_lift1 {F : Finset E → Finset E → Prop} {J S : Finset E} {e : E}
    (he : e∈S) (hj : e∉J) (A B : FiberBasis F (insert e J) S) :
    fiberLift0 he A ≠ fiberLift1 he hj B := by
  intro h
  have H := congrArg Subtype.val h
  exact fiberBasis_insert_no_mem A (H.symm ▸ Finset.mem_insert_self _ _)

theorem fiberForget_pair_cover {F : Finset E → Finset E → Prop}
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    {J S : Finset E} {e : E} (he : e ∈ S) (hj : e ∉ J) :
    ∀ a b, fiberForget hF (J:=J) (S:=S) e a = fiberForget hF e b →
      a=b ∨ ∃ q, (a=fiberLift0 he q ∧ b=fiberLift1 he hj q) ∨
                  (a=fiberLift1 he hj q ∧ b=fiberLift0 he q) := by
  have forward (a b : FiberBasis F J S) (H : a.val.erase e=b.val.erase e)
      (ha : e∉a.val) (hb : e∈b.val) :
      ∃ q, a=fiberLift0 he q ∧ b=fiberLift1 he hj q := by
    have H' : b.val=insert e a.val := by
      rw [Finset.erase_eq_of_notMem ha] at H
      rw [H,Finset.insert_erase hb]
    have hb' : liveFiber F J S (insert e a.val) := H' ▸ b.property.2
    let q : FiberBasis F (insert e J) S :=
      ⟨a.val,fun i hi=>by
        obtain ⟨hs,hj'⟩ := Finset.mem_sdiff.mp (a.property.1 hi)
        exact Finset.mem_sdiff.mpr ⟨hs,fun hin=>(Finset.mem_insert.mp hin).elim (fun eq=>ha (eq ▸ hi)) hj'⟩,
        (liveFiber_insert_iff F J S _ he).mpr ⟨a.property.2,hb'⟩⟩
    exact ⟨q,rfl,Subtype.ext H'⟩
  intro a b h
  have H : a.val.erase e=b.val.erase e := congrArg Subtype.val h
  by_cases ha : e∈a.val <;> by_cases hb : e∈b.val
  · left
    exact Subtype.ext (by
      have K := congrArg (insert e) H
      simpa only [Finset.insert_erase ha,Finset.insert_erase hb] using K)
  · obtain ⟨q,hb',ha'⟩ := forward b a H.symm hb ha
    exact Or.inr ⟨q,Or.inr ⟨ha',hb'⟩⟩
  · obtain ⟨q,ha',hb'⟩ := forward a b H ha hb
    exact Or.inr ⟨q,Or.inl ⟨ha',hb'⟩⟩
  · left
    exact Subtype.ext (by simpa only [Finset.erase_eq_of_notMem ha,Finset.erase_eq_of_notMem hb] using H)

theorem fiberDifference_cokernel {F : Finset E → Finset E → Prop}
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    {J S : Finset E} {e : E} (he : e ∈ S) (hj : e ∉ J)
    (hp : Function.Surjective (fiberForget hF (J:=J) (S:=S) e)) :
    Function.Surjective (collapsePairs (fiberLift0 (F:=F) he) (fiberLift1 he hj)) ∧
    (fiberDifferenceMap hF J S e).range =
      (collapsePairs (fiberLift0 (F:=F) he) (fiberLift1 he hj)).ker := by
  constructor
  · apply collapsePairs_surj _ _ ?_ (fiberLift0_ne_lift1 he hj)
    intro A B h
    exact Subtype.ext (congrArg (fun t : FiberBasis F J S => t.val) h)
  · apply pullAlong_range_eq_collapsePairs_ker _ hp _ _ ?_ (fiberForget_pair_cover hF he hj)
    intro q
    apply Subtype.ext
    change q.val.erase e = (insert e q.val).erase e
    rw [Finset.erase_insert (fiberBasis_insert_no_mem q),
      Finset.erase_eq_of_notMem (fiberBasis_insert_no_mem q)]

#print axioms fiberDifference_cokernel
end KiwiLean.Speyer.Structure.Cells
