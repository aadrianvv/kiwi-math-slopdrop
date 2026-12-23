import KiwiLean.R412.ShapeSearch

/-! A concrete small-word vertex address for every shape, including inadmissible
guesses. No Fintype.equivFin or hidden enumeration of a subtype is evaluated. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
variable {h n:ℕ} {X:Type}

def nodeKey (b:Shape h) : b.Nodes→ℕ×ℕ
  | .inl (.inl i) => (0,i.val)
  | .inl (.inr i) => (1,i.val.val)
  | .inr (i,false) => (2,i.val.val)
  | .inr (i,true) => (3,i.val.val)
theorem nodeKey_injective (b:Shape h) : Function.Injective (nodeKey b) := by
  intro a d e
  rcases a with (a|a)|⟨a,u⟩ <;> rcases d with (d|d)|⟨d,v⟩ <;>
    (try cases u) <;> (try cases v) <;> simp_all [nodeKey,Fin.val_inj,Subtype.val_inj]
theorem nodeKey_width (b:Shape h) (a:b.Nodes) : (nodeKey b a).1≤3 ∧ (nodeKey b a).2<h+1 := by
  have hv:=b.1.isLt; have he:=b.2.1.isLt
  rcases a with (i|i)|⟨i,u⟩
  · exact ⟨by norm_num [nodeKey],i.isLt.trans hv⟩
  · exact ⟨by norm_num [nodeKey],i.val.isLt.trans he⟩
  cases u <;> exact ⟨by norm_num [nodeKey],i.val.isLt.trans he⟩

def vertexKey (name:X→Fin n) (b:Shape h) : X⊕b.Nodes→ℕ×ℕ
  | .inl x => (0,(name x).val)
  | .inr z => ((nodeKey b z).1+1,(nodeKey b z).2)
theorem vertexKey_injective (name:X↪Fin n) (b:Shape h) :
    Function.Injective (vertexKey name b) := by
  rintro (a|a) (d|d) e
  · exact congrArg Sum.inl (name.injective (Fin.ext (congrArg Prod.snd e)))
  · have u:=congrArg Prod.fst e
    change 0=(nodeKey b d).1+1 at u; omega
  · have u:=congrArg Prod.fst e
    change (nodeKey b a).1+1=0 at u; omega
  have u:=congrArg Prod.fst e; have v:=congrArg Prod.snd e
  change (nodeKey b a).1+1=(nodeKey b d).1+1 at u
  exact congrArg Sum.inr (nodeKey_injective b (Prod.ext (by omega) v))
theorem vertexKey_width (name:X→Fin n) (b:Shape h) (a:X⊕b.Nodes) :
    (vertexKey name b a).1≤4 ∧ (vertexKey name b a).2≤n+h := by
  rcases a with x|z
  · have t:=(name x).isLt; exact ⟨by norm_num [vertexKey],by change (name x).val≤n+h; omega⟩
  have u:=nodeKey_width b z; change (nodeKey b z).1+1≤4 ∧ (nodeKey b z).2≤n+h; omega
theorem equality_by_small_cells [DecidableEq X] (name:X↪Fin n) (b:Shape h) (a d:X⊕b.Nodes) :
    decide (a=d)=decide (vertexKey name b a=vertexKey name b d) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,(vertexKey_injective name b).eq_iff]
#print axioms nodeKey_injective
#print axioms vertexKey_injective
#print axioms vertexKey_width
#print axioms equality_by_small_cells
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

