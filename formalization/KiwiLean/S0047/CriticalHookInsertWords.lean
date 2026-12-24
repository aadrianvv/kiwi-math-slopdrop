import KiwiLean.S0047.CriticalHookIsolatedColor
import Mathlib.GroupTheory.Perm.Fin

/-! A distinguished new row: the group fixing its coordinate is exactly S_r.
The actual new skew polytabloid is the embedded old skew polytabloid, and its
position-zero cyclic subspace is the old skew module, not merely a quotient. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

def liftZero {n:ℕ} (g:Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.Perm.decomposeFin.symm (0,g)

@[simp] lemma liftZero_zero {n:ℕ} (g:Equiv.Perm (Fin n)) : liftZero g 0=0 := by simp [liftZero]
@[simp] lemma liftZero_succ {n:ℕ} (g:Equiv.Perm (Fin n)) (i:Fin n) :
    liftZero g i.succ=(g i).succ := by simp [liftZero]
lemma liftZero_sign {n:ℕ} (g:Equiv.Perm (Fin n)) : Equiv.Perm.sign (liftZero g)=Equiv.Perm.sign g := by
  simp [liftZero]
lemma decomposed_fst {n:ℕ} (g:Equiv.Perm (Fin (n+1))) : (Equiv.Perm.decomposeFin g).1=g 0 := by
  obtain ⟨⟨j,h⟩,rfl⟩:=Equiv.Perm.decomposeFin.symm.surjective g
  simp
lemma lifted_of_fix {n:ℕ} {g:Equiv.Perm (Fin (n+1))} (h:g 0=0) :
    liftZero (Equiv.Perm.decomposeFin g).2=g := by
  have E:(0,(Equiv.Perm.decomposeFin g).2)=Equiv.Perm.decomposeFin g :=
    Prod.ext ((decomposed_fst g).trans h).symm rfl
  change Equiv.Perm.decomposeFin.symm _=g
  rw [E,Equiv.symm_apply_apply]

def insertRow {r d:ℕ} (c:Fin d) : WordSpace r d →ₗ[ℂ] WordSpace (r+1) d where
  toFun f w:=if w 0=c then f (fun i=>w i.succ) else 0
  map_add' f g:=by funext w;by_cases h:w 0=c <;> simp [h]
  map_smul' z f:=by funext w;by_cases h:w 0=c <;> simp [h]

lemma insertRow_injective {r d:ℕ} (c:Fin d) : Function.Injective (insertRow (r:=r) c) := by
  intro f h eq;funext w
  have a:=congrFun eq (Fin.cons c w)
  simpa [insertRow] using a

lemma insertRow_comm {r d:ℕ} (g:Equiv.Perm (Fin r)) (c:Fin d) (f:WordSpace r d) :
    wordRep (r+1) d (liftZero g) (insertRow c f)=insertRow c (wordRep r d g f) := by
  funext w; simp [wordRep,insertRow,Function.comp_def]

lemma insertRow_single {r d:ℕ} (c:Fin d) (w:Fin r→Fin d) :
    insertRow c (Pi.single w (1:ℂ))=Pi.single (Fin.cons c w) (1:ℂ) := by
  funext v
  have F : v=Fin.cons c w ↔ (v 0=c ∧ (fun i:Fin r=>v i.succ)=w) := by
    constructor
    · rintro rfl;simp
    · rintro ⟨h,j⟩;funext i
      exact Fin.cases (by simpa using h) (fun k=>by simpa using congrFun j k) i
  simp only [insertRow,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,F]
  split_ifs <;> simp_all

section
variable {r:ℕ} {θ μ ν:YoungDiagram} (t:SkewTableau r θ μ)
  (s:SkewTableau (r+1) θ ν) (tail:∀j,(s j.succ).val=(t j).val)
  (uniq:∀j,(s j).val.2=(s 0).val.2 → j=0)

def liftColumn (g:skewColumnGroup t) : skewColumnGroup s :=
  ⟨liftZero g.val,by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp
    · simp only [liftZero_succ,tail]
      exact g.property j⟩

def columnEquivalence : skewColumnGroup t ≃ skewColumnGroup s where
  toFun:=liftColumn t s tail
  invFun g:=⟨(Equiv.Perm.decomposeFin g.val).2,by
    have e:=lifted_of_fix (uniq _ (g.property 0))
    intro j
    have H:=g.property j.succ
    rw [←e,liftZero_succ,tail,tail] at H
    exact H⟩
  left_inv g:=by
    apply Subtype.ext
    change (Equiv.Perm.decomposeFin (Equiv.Perm.decomposeFin.symm (0,g.val))).2=g.val
    rw [Equiv.apply_symm_apply]
  right_inv g:=Subtype.ext (lifted_of_fix (uniq _ (g.property 0)))

include tail uniq in
theorem inserted_polytabloid : skewPolytabloid s=insertRow (skewRow s 0) (skewPolytabloid t) := by
  classical
  have row : skewRow s=Fin.cons (skewRow s 0) (skewRow t) := by
    funext j
    refine Fin.cases (by simp) (fun i=>?_) j
    apply Fin.ext
    exact congrArg Prod.fst (tail i)
  let e:=columnEquivalence t s tail uniq
  let := Fintype.ofFinite (skewColumnGroup t)
  let := Fintype.ofFinite (skewColumnGroup s)
  unfold skewPolytabloid
  rw [map_sum]
  apply (Equiv.sum_comp e (fun g:skewColumnGroup s =>
    ((Equiv.Perm.sign g.val : ℤ):ℂ) • wordRep _ _ g.val (Pi.single (skewRow s) 1))).symm.trans
  apply Finset.sum_congr rfl; intro g _
  change ((Equiv.Perm.sign (liftZero g.val):ℤ):ℂ) • wordRep _ _ (liftZero g.val) (Pi.single (skewRow s) 1)=_
  rw [liftZero_sign,row,←insertRow_single,insertRow_comm,map_smul]
  simp

include tail uniq in
theorem fixed_fiber_is_skew :
    positionOrbit (skewPolytabloid s) 0 0=
    Submodule.map (insertRow (skewRow s 0)) (skewSpecht t).toSubmodule := by
  have gen:=inserted_polytabloid t s tail uniq
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨g,fg,rfl⟩
    let h:=(Equiv.Perm.decomposeFin g).2
    refine ⟨wordRep _ _ h (skewPolytabloid t),Submodule.subset_span ⟨h,rfl⟩,?_⟩
    rw [gen,←lifted_of_fix fg,insertRow_comm]
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro z ⟨g,rfl⟩
    apply Submodule.subset_span
    refine ⟨liftZero g,liftZero_zero g,?_⟩
    rw [gen,insertRow_comm]
end

#print axioms inserted_polytabloid
#print axioms fixed_fiber_is_skew
end
end KiwiLean.S0047.CriticalHook
