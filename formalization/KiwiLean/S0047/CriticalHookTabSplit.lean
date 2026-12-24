import KiwiLean.S0047.CriticalHookTabLabels
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew

/-! Deleting a retained staircase corner adds an arbitrary free letter to
semistandard skew fillings; this is a genuine bijection, not only a formula
for an upper bound or a statement assuming skew branching. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl TauCeti Finset
open scoped Classical
noncomputable section

variable {m r:ℕ} (p:Level m r) (x:Cell) (cx:x∈corners m∩p.val.cells)

abbrev oldSites := CellSet p.val (staircase m)
abbrev newSites := CellSet (descend p x cx).val (staircase m)

lemma plus_sites : (staircase m).cells \ (descend p x cx).val.cells=insert x ((staircase m).cells\p.val.cells):=
  deleted_erase p.property.1 (mem_inter.mp cx).1

include cx in
lemma corner_not_old : x∉(staircase m).cells\p.val.cells :=fun h=>(mem_sdiff.mp h).2 (mem_inter.mp cx).2

def includeSite (z:oldSites p) : newSites p x cx :=
  ⟨z.val,plus_sites p x cx ▸ mem_insert_of_mem z.property⟩

def cornerSite : newSites p x cx := ⟨x,plus_sites p x cx ▸ mem_insert_self _ _⟩

def oldSite (z:newSites p x cx) (h:z.val≠x) : oldSites p :=
  ⟨z.val,(mem_insert.mp ((plus_sites p x cx) ▸ z.property)).resolve_left h⟩

def addLetter {n:ℕ} (f:Labels n p.val (staircase m)) (a:Fin n) (z:newSites p x cx) : Fin n :=
  if h:z.val=x then a else f.val (oldSite p x cx z h)

lemma nonsingleton_row {u v:newSites p x cx} (s:u.val.1=v.val.1) (t:u.val.2<v.val.2) : u.val≠x ∧ v.val≠x := by
  have ne:u.val≠v.val:=fun e=>t.ne (congrArg Prod.snd e)
  constructor
  · intro h;have j:v.val≠x:=fun w=>ne (h.trans w.symm)
    exact (old_avoids_box p cx (oldSite p x cx v j).property).1 (s.symm.trans (congrArg Prod.fst h))
  · intro h;have j:u.val≠x:=fun w=>ne (w.trans h.symm)
    exact (old_avoids_box p cx (oldSite p x cx u j).property).1 (s.trans (congrArg Prod.fst h))

lemma nonsingleton_col {u v:newSites p x cx} (s:u.val.2=v.val.2) (t:u.val.1<v.val.1) : u.val≠x ∧ v.val≠x := by
  have ne:u.val≠v.val:=fun e=>t.ne (congrArg Prod.fst e)
  constructor
  · intro h;have j:v.val≠x:=fun w=>ne (h.trans w.symm)
    exact (old_avoids_box p cx (oldSite p x cx v j).property).2 (s.symm.trans (congrArg Prod.snd h))
  · intro h;have j:u.val≠x:=fun w=>ne (w.trans h.symm)
    exact (old_avoids_box p cx (oldSite p x cx u j).property).2 (s.trans (congrArg Prod.snd h))

def fillLetter {n:ℕ} (f:Labels n p.val (staircase m)) (a:Fin n) : Labels n (descend p x cx).val (staircase m) := by
  refine ⟨addLetter p x cx f a,?_⟩;intro u v;constructor
  · intro s t;obtain ⟨hu,hv⟩:=nonsingleton_row p x cx s t
    simp only [addLetter,dite_eq_right hu,dite_eq_right hv]
    exact (f.property (oldSite p x cx u hu) (oldSite p x cx v hv)).1 s t
  · intro s t;obtain ⟨hu,hv⟩:=nonsingleton_col p x cx s t
    simp only [addLetter,dite_eq_right hu,dite_eq_right hv]
    exact (f.property (oldSite p x cx u hu) (oldSite p x cx v hv)).2 s t

def forgetLetter {n:ℕ} (f:Labels n (descend p x cx).val (staircase m)) : Labels n p.val (staircase m) :=
  ⟨fun z=>f.val (includeSite p x cx z),fun u v=>f.property (includeSite p x cx u) (includeSite p x cx v)⟩

def labelsCornerEquiv (n:ℕ) : Labels n (descend p x cx).val (staircase m) ≃ Labels n p.val (staircase m) × Fin n where
  toFun f:=(forgetLetter p x cx f,f.val (cornerSite p x cx))
  invFun v:=fillLetter p x cx v.1 v.2
  left_inv f:=by
    apply Subtype.ext;funext z;change addLetter p x cx _ _ z=f.val z
    by_cases h:z.val=x
    · rw [addLetter,dite_eq_left h];exact congrArg f.val (Subtype.ext h.symm)
    · rw [addLetter,dite_eq_right h];rfl
  right_inv v:=by
    apply Prod.ext
    · apply Subtype.ext;funext z;change addLetter p x cx v.1 v.2 (includeSite p x cx z)=v.1.val z
      have ne:(includeSite p x cx z).val≠x:=fun h=>corner_not_old p x cx (h ▸ z.property)
      rw [addLetter,dite_eq_right ne];rfl
    · change addLetter p x cx v.1 v.2 (cornerSite p x cx)=v.2
      exact dite_eq_left rfl

def skewCornerEquiv (n:ℕ) : BoundedSkewSSYT n (descend p x cx).val (staircase m) ≃
    BoundedSkewSSYT n p.val (staircase m) × Fin n :=
  (tabLabelsEquiv (descend p x cx).property.1).trans ((labelsCornerEquiv p x cx n).trans
    (Equiv.prodCongr (tabLabelsEquiv p.property.1).symm (Equiv.refl _)))

#print axioms skewCornerEquiv
end
end KiwiLean.S0047.CriticalHook
