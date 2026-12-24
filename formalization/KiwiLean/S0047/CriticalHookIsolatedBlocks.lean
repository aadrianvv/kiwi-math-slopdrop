import KiwiLean.S0047.CriticalHookIsolatedColor

/-! Block diagonalization by the distinguished label, before taking traces.
These are subspaces in the literal permutation-word representation. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

variable {n d:ℕ} (v:WordSpace n d) (i:Fin n)

lemma positionOrbit_action {j:Fin n} (g:Equiv.Perm (Fin n)) {z:WordSpace n d}
    (h:z∈positionOrbit v i j) : wordRep n d g z∈positionOrbit v i (g j) := by
  have L:positionOrbit v i j≤(positionOrbit v i (g j)).comap (wordRep n d g) := by
    apply Submodule.span_le.mpr
    rintro u ⟨f,hf,rfl⟩
    change wordRep n d g (wordRep n d f v)∈positionOrbit v i (g j)
    exact Submodule.subset_span ⟨g*f,congrArg g hf,(Module.End.mul_apply ..).symm.trans (congrArg (fun T=>T v) (map_mul (wordRep n d) g f).symm)⟩
  exact L h

def fiberMove (g:Equiv.Perm (Fin n)) (j:Fin n) : positionOrbit v i j ≃ₗ[ℂ] positionOrbit v i (g j) where
  toFun x:=⟨wordRep n d g x.val,positionOrbit_action _ _ _ x.property⟩
  invFun x:=⟨wordRep n d g⁻¹ x.val,by simpa using positionOrbit_action v i g⁻¹ x.property⟩
  map_add' x y:=Subtype.ext (map_add _ _ _)
  map_smul' z x:=Subtype.ext (map_smul _ _ _)
  left_inv x:=by apply Subtype.ext;change wordRep n d g⁻¹ (wordRep n d g x.val)=_;rw [←Module.End.mul_apply,←map_mul,inv_mul_cancel,map_one];rfl
  right_inv x:=by apply Subtype.ext;change wordRep n d g (wordRep n d g⁻¹ x.val)=_;rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one];rfl

def positionSum : (∀j,positionOrbit v i j) →ₗ[ℂ] WordSpace n d where
  toFun f:=∑j,(f j).val
  map_add' f g:=by change (∑j,((f j).val+(g j).val))=_;rw [Finset.sum_add_distrib]
  map_smul' a f:=by change (∑j,a • (f j).val)=_;rw [Finset.smul_sum];rfl

lemma positionSum_range : LinearMap.range (positionSum v i)=(cyclic (wordRep n d) v).toSubmodule := by
  rw [←positionOrbit_iSup v i]
  apply le_antisymm
  · rintro w ⟨f,rfl⟩
    change (∑j,(f j).val) ∈ (⨆k,positionOrbit v i k)
    apply Submodule.sum_mem;intro j _
    exact (le_iSup (fun k=>positionOrbit v i k) j) (f j).property
  · apply iSup_le
    intro j w hw
    let x:positionOrbit v i j:=⟨w,hw⟩
    let z : ∀k,positionOrbit v i k := Pi.single j x
    refine ⟨z,?_⟩
    change (∑k,(z k).val)=w
    rw [Finset.sum_eq_single j]
    · simp [z,x]
    · intro k _ h;simp [z,h]
    · simp

lemma positionSum_injective {c:Fin d} (h:v∈positionSlice i c) : Function.Injective (positionSum v i) := by
  apply (injective_iff_map_eq_zero _).2
  intro f hf;funext j;apply Subtype.ext
  exact positionOrbit_sum_injective h (fun k=>(f k).val) (fun k=>(f k).property) hf j

def splitPositions {c:Fin d} (h:v∈positionSlice i c) :
    (∀j,positionOrbit v i j) ≃ₗ[ℂ] (cyclic (wordRep n d) v).toSubmodule :=
  (LinearEquiv.ofInjective (positionSum v i) (positionSum_injective v i h)).trans
    (LinearEquiv.ofEq _ _ (positionSum_range v i))

theorem splitPositions_action {c:Fin d} (h:v∈positionSlice i c) (g:Equiv.Perm (Fin n))
    (x:∀j,positionOrbit v i j) (y:∀j,positionOrbit v i j)
    (hy:∀j,(y (g j)).val=wordRep n d g (x j).val) :
    (splitPositions v i h y).val=wordRep n d g (splitPositions v i h x).val := by
  change (∑j,(y j).val)=wordRep n d g (∑j,(x j).val)
  rw [map_sum,←Equiv.sum_comp g (fun j=>(y j).val)]
  exact Finset.sum_congr rfl fun j _=>hy j

#print axioms splitPositions
#print axioms splitPositions_action
end
end KiwiLean.S0047.CriticalHook
