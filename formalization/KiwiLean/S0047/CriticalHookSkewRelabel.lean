import KiwiLean.S0047.CriticalHookIsolatedColor
import OAI.RepresentationTheory.Saxl.CyclicSector

/-! The concrete skew Specht subrepresentation is literally independent of the
enumeration of its cells. A retained-corner edge always admits an enumeration
with the new isolated box at label 0 and the old labels shifted by one. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

variable {r:ℕ} {θ μ:YoungDiagram}

def posRename (t s : SkewTableau r θ μ) : Equiv.Perm (Fin r):= t.trans s.symm

lemma rename_apply (t s:SkewTableau r θ μ) (i:Fin r) : s (posRename t s i)=t i := by
  simp [posRename]
lemma rename_inv_apply (t s:SkewTableau r θ μ) (i:Fin r) : t ((posRename t s)⁻¹ i)=s i := by
  change t (t.symm (s i))=s i
  exact t.apply_symm_apply _
lemma rename_row (t s:SkewTableau r θ μ) : skewRow s=skewRow t ∘ ⇑((posRename t s)⁻¹ : Equiv.Perm (Fin r)) := by
  funext i; apply Fin.ext
  exact congrArg (fun z:↥(θ.cells \ μ.cells)=>z.val.1) (rename_inv_apply t s i).symm

def posColumn (t s :SkewTableau r θ μ) : skewColumnGroup t ≃ skewColumnGroup s where
  toFun g:=⟨posRename t s * g.val * (posRename t s)⁻¹,by
    intro i
    change (s (posRename t s (g.val ((posRename t s)⁻¹ i)))).val.2=(s i).val.2
    rw [rename_apply,←rename_inv_apply t s i]
    exact g.property _⟩
  invFun g:=⟨(posRename t s)⁻¹*g.val*posRename t s,by
    intro i
    change (t ((posRename t s)⁻¹ (g.val (posRename t s i)))).val.2=(t i).val.2
    rw [rename_inv_apply,←rename_apply t s i]
    exact g.property _⟩
  left_inv g:=by apply Subtype.ext;change _⁻¹*(_*g.val*_⁻¹)*_=g.val;group
  right_inv g:=by apply Subtype.ext;change _*(_⁻¹*g.val*_)*_⁻¹=g.val;group

theorem skewPoly_rename (t s:SkewTableau r θ μ) :
    skewPolytabloid s=wordRep _ _ (posRename t s) (skewPolytabloid t) := by
  classical
  let e:=posRename t s
  have single : Pi.single (skewRow s) (1:ℂ)=wordRep _ _ e (Pi.single (skewRow t) 1) := by
    rw [OAI.Saxl.wordRep_single,rename_row t s]
  let := Fintype.ofFinite (skewColumnGroup t)
  let := Fintype.ofFinite (skewColumnGroup s)
  unfold skewPolytabloid
  rw [map_sum]
  apply (Equiv.sum_comp (posColumn t s) (fun g:skewColumnGroup s =>
    ((Equiv.Perm.sign g.val : ℤ):ℂ) • wordRep _ _ g.val (Pi.single (skewRow s) 1))).symm.trans
  apply Finset.sum_congr rfl;intro g _
  change ((Equiv.Perm.sign (e*g.val*e⁻¹):ℤ):ℂ) • wordRep _ _ (e*g.val*e⁻¹) (Pi.single (skewRow s) 1)=_
  have S : Equiv.Perm.sign (e*g.val*e⁻¹)=Equiv.Perm.sign g.val := by simp [mul_comm,mul_left_comm]
  rw [S,single,map_smul,←Module.End.mul_apply,←map_mul,inv_mul_cancel_right]
  rw [map_mul,Module.End.mul_apply]

theorem skewSpecht_eq (t s:SkewTableau r θ μ) : skewSpecht t=skewSpecht s := by
  unfold skewSpecht
  rw [skewPoly_rename t s,cyclic_action_eq]

theorem adapted_enumeration {m r:ℕ} (p:Level m r) (q:Level m (r+1))
    (t:SkewTableau r (staircase m) p.val) (E:Link p q) :
    ∃s:SkewTableau (r+1) (staircase m) q.val,
      (∀j,(s j.succ).val=(t j).val) ∧
      (∀j,(s j).val.1=(s 0).val.1 → j=0) ∧
      (∀j,(s j).val.2=(s 0).val.2 → j=0) := by
  obtain ⟨x,cx,eq⟩:=E
  have ed : deleted m q.val=insert x (deleted m p.val) := by
    rw [descend_uniq cx eq]; exact deleted_erase p.property.1 (mem_inter.mp cx).1
  have xoff : x∉deleted m p.val := fun h=>(mem_sdiff.mp h).2 (mem_inter.mp cx).2
  let lift (a:↥(deleted m p.val)) : ↥(deleted m q.val) :=
    ⟨a.val,ed ▸ mem_insert_of_mem a.property⟩
  let x0 : ↥(deleted m q.val):=⟨x,ed ▸ mem_insert_self _ _⟩
  let f : Fin (r+1)→↥(deleted m q.val):= Fin.cons x0 (fun j=>lift (t j))
  have J (j:Fin r): f j.succ=lift (t j):=by simp [f]
  have F : f 0=x0:=by simp [f]
  have neq (j:Fin r): (t j).val≠x :=fun e=>xoff (e ▸ (t j).property)
  have inject:Function.Injective f := by
    intro i j
    refine Fin.cases (motive:=fun i=>f i=f j→i=j) ?_ (fun i=>?_) i
    · refine Fin.cases (motive:=fun j=>f 0=f j→0=j) (fun _=>rfl) (fun j e=>?_) j
      exact False.elim (neq j (congrArg Subtype.val (F.symm.trans (e.trans (J j)))).symm)
    · refine Fin.cases (motive:=fun j=>f i.succ=f j→i.succ=j) (fun e=>?_) (fun j e=>?_) j
      · exact False.elim (neq i (congrArg Subtype.val ((J i).symm.trans (e.trans F))))
      · exact congrArg Fin.succ (t.injective (Subtype.ext (congrArg (fun z:↥(deleted m q.val)=>z.val) ((J i).symm.trans (e.trans (J j))))))
  have onto:Function.Surjective f := by
    intro z
    have Z:z.val∈insert x (deleted m p.val) := (congrArg (fun b:Finset Cell=>z.val∈b) ed) ▸ z.property
    rcases mem_insert.mp Z with ex|old
    · exact ⟨0,F.trans (Subtype.ext ex.symm)⟩
    · let y : ↥(deleted m p.val):=⟨z.val,old⟩
      exact ⟨(t.symm y).succ,(J _).trans (Subtype.ext (congrArg (fun z:↥(deleted m p.val)=>z.val) (t.apply_symm_apply y)))⟩
  let s:SkewTableau (r+1) (staircase m) q.val:=Equiv.ofBijective f ⟨inject,onto⟩
  have zero:(s 0).val=x:=congrArg Subtype.val F
  have tail (j:Fin r):(s j.succ).val=(t j).val:=congrArg Subtype.val (J j)
  refine ⟨s,tail,?_,?_⟩
  · intro j;refine Fin.cases (fun _=>rfl) (fun i h=>?_) j
    exact False.elim ((old_avoids_box p cx (t i).property).1 ((congrArg Prod.fst (tail i)).symm.trans (h.trans (congrArg Prod.fst zero))))
  · intro j;refine Fin.cases (fun _=>rfl) (fun i h=>?_) j
    exact False.elim ((old_avoids_box p cx (t i).property).2 ((congrArg Prod.snd (tail i)).symm.trans (h.trans (congrArg Prod.snd zero))))

#print axioms skewSpecht_eq
#print axioms adapted_enumeration
end
end KiwiLean.S0047.CriticalHook
