import KiwiLean.R418.ComponentPalette

/-! True local unordered types and their transports under ambient
automorphisms. Numberings of the finite palettes are *not* supposed
equivariant; it is the quotient of the finite-exterior matching relation
itself that moves from one component to the next. -/
namespace KiwiLean.R418
open Finset
variable {α : Type*} {G : Subgroup (Equiv.Perm α)}

abbrev LocalSets (C : Set α) (m : ℕ) := {s : Set.powersetCard α m // ∀x∈s.val,x∈C}

lemma exterior_set_eq_map {C : Set α} {s t : Finset α} : ExteriorSetTypeEq G C s t ↔
    ∀D : Finset α, (∀x∈D,x∉C) → ∃g : G,(∀x∈D,g.val x=x) ∧ s.map g.val.toEmbedding=t := by
  constructor
  · intro h D hD
    obtain ⟨g,hg,fix,move⟩ := h D hD
    exact ⟨⟨g,hg⟩,fix,Finset.ext (fun z=>Finset.mem_map.trans (move z))⟩
  · intro h D hD
    obtain ⟨g,fix,move⟩ := h D hD
    exact ⟨g.val,g.property,fix,fun z=>by rw [←move]; exact (Finset.mem_map (f:=g.val.toEmbedding) (b:=z) (s:=s)).symm⟩

def exteriorSetSetoid (G : Subgroup (Equiv.Perm α)) (C : Set α) (m : ℕ) : Setoid (LocalSets C m) where
  r x y := ExteriorSetTypeEq G C x.val.val y.val.val
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro x; apply exterior_set_eq_map.mpr; intro D _; exact ⟨1,by simp,Finset.map_refl⟩
    · intro x y he; apply exterior_set_eq_map.mpr; intro D hD
      obtain ⟨g,hfix,hmove⟩ := exterior_set_eq_map.mp he D hD
      refine ⟨g⁻¹,fun z hz=>?_,?_⟩
      · change g.val.symm z=z
        simpa only [Equiv.symm_apply_apply] using (congrArg g.val.symm (hfix z hz)).symm
      · rw [←hmove,Finset.map_map]; simp
    · intro x y z xy yz; apply exterior_set_eq_map.mpr; intro D hD
      obtain ⟨g,hg,first⟩ := exterior_set_eq_map.mp xy D hD
      obtain ⟨h,hh,second⟩ := exterior_set_eq_map.mp yz D hD
      refine ⟨h*g,fun a ha=>(congrArg h.val (hg a ha)).trans (hh a ha),?_⟩
      rw [←second,←first,Finset.map_map]; rfl

abbrev ExteriorSetPalette (G : Subgroup (Equiv.Perm α)) (C : Set α) (m : ℕ) := Quotient (exteriorSetSetoid G C m)

/-- The non-equivariant local numbering supplied by the compression
lemma is equivalent to an honest embedding of *intrinsic* local types. -/
noncomputable def intrinsicPaletteEmbedding {C : Set α} {m K : ℕ}
    (col : LocalSets C m → Fin K) (correct : ∀x y, col x=col y ↔ ExteriorSetTypeEq G C x.val.val y.val.val) :
    ExteriorSetPalette G C m ↪ Fin K where
  toFun := Quotient.lift col (fun x y h=>(correct x y).mpr h)
  inj' := by
    intro x y h
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b => exact Quotient.sound ((correct a b).mp h)

noncomputable def translateLocalSet {C : Set α} (g : G) {m : ℕ} (x : LocalSets C m) : LocalSets (g.val '' C) m := by
  classical
  refine ⟨⟨x.val.val.map g.val.toEmbedding,(Finset.card_map _).trans x.val.property⟩,?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
  exact ⟨w,x.property w hw,rfl⟩

/-- Conjugate the actual stabilizer witnesses. Testing a finite exterior
D after transport means testing its exact inverse image before transport. -/
theorem exteriorSet_translate {C : Set α} (g : G) {m : ℕ} {x y : LocalSets C m}
    (eq : ExteriorSetTypeEq G C x.val.val y.val.val) :
    ExteriorSetTypeEq G (g.val '' C) (translateLocalSet g x).val.val (translateLocalSet g y).val.val := by
  classical
  apply exterior_set_eq_map.mpr
  intro D hD
  let E := D.map g.val.symm.toEmbedding
  have outside : ∀z∈E,z∉C := by
    rintro z hz hzC
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    exact hD w hw ⟨_,hzC,g.val.apply_symm_apply _⟩
  obtain ⟨k,fix,move⟩ := exterior_set_eq_map.mp eq E outside
  let h := g*k*g⁻¹
  refine ⟨h,?_,?_⟩
  · intro z hz
    change g.val (k.val (g.val.symm z))=z
    exact (congrArg g.val (fix (g.val.symm z) (Finset.mem_map_of_mem g.val.symm.toEmbedding hz))).trans (g.val.apply_symm_apply z)
  · change (x.val.val.map g.val.toEmbedding).map h.val.toEmbedding=y.val.val.map g.val.toEmbedding
    rw [←move,Finset.map_map,Finset.map_map]
    apply congrArg (fun e : α ↪ α => x.val.val.map e)
    ext z
    change g.val (k.val (g.val.symm (g.val z)))=g.val (k.val z)
    rw [g.val.symm_apply_apply]

noncomputable def transportExteriorPalette {C : Set α} (g : G) (m : ℕ) :
    ExteriorSetPalette G C m → ExteriorSetPalette G (g.val '' C) m :=
  Quotient.map (translateLocalSet g) (fun _ _ h=>exteriorSet_translate g h)

#print axioms intrinsicPaletteEmbedding
#print axioms transportExteriorPalette
end KiwiLean.R418
