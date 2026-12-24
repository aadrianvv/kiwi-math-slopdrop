import KiwiLean.R418.ExteriorSetTransport
import KiwiLean.R418.InfiniteStabilizerBurnside

/-! The two actions in the twisting comparison, realized on one common
position stabilizer. Finite local palette numberings are used only to
bound fibre cardinalities and are never asserted to commute with it. -/
namespace KiwiLean.R418
open Equiv MulAction Finset
variable {ι Γ α : Type*} [Group Γ]

/-- Covariant transports along the genuine position action. The explicit
target and equality avoid reliance on a global trivialization of the
family, including when several positions carry different quotient types. -/
structure PaletteTransport (ρ : Γ→*Equiv.Perm ι) (P : ι→Type*) where
  push (g : Γ) (i j : ι) (eq : ρ g i=j) : P i→P j
  unit (i) (eq : ρ 1 i=i) (x) : push 1 i i eq x=x
  comp (g h : Γ) (i j k : ι) (ij : ρ h i=j) (jk : ρ g j=k) (ik : ρ (g*h) i=k) (x) :
    push (g*h) i k ik x=push g j k jk (push h i j ij x)

namespace PaletteTransport
variable {ρ : Γ→*Equiv.Perm ι} {P : ι→Type*} (F : PaletteTransport ρ P)

def translate (g : Γ) (x : ∀i,P i) (j : ι) : P j :=
  F.push g ((ρ g).symm j) j ((ρ g).apply_symm_apply j) (x ((ρ g).symm j))

theorem translate_at (g : Γ) (x : ∀i,P i) (i j : ι) (eq : ρ g i=j) :
    F.translate g x j=F.push g i j eq (x i) := by
  unfold translate
  have inv : (ρ g).symm j=i := (ρ g).symm_apply_eq.mpr eq.symm
  subst i
  rfl

@[instance_reducible] def action : MulAction Γ (∀i,P i) where
  smul := F.translate
  one_smul x := funext (fun i=>by
    change F.translate 1 x i=x i
    have e : ρ 1 i=i := by simp
    rw [F.translate_at 1 x i i e,F.unit])
  mul_smul g h x := funext (fun k=>by
    change F.translate (g*h) x k=F.translate g (F.translate h x) k
    obtain ⟨i,ei⟩ := (ρ (g*h)).surjective k
    let j := ρ h i
    have ej : ρ g j=k := by simpa only [map_mul,Equiv.Perm.mul_apply,j] using ei
    rw [F.translate_at (g*h) x i k ei,F.translate_at g (F.translate h x) j k ej,
      F.translate_at h x i j rfl,F.comp g h i j k rfl ej ei])

end PaletteTransport

private def pushLocal {G : Subgroup (Equiv.Perm α)} (g : G) {C D : Set α} {n m : ℕ}
    (cells : g.val '' C=D) (sizes : n=m) (x : LocalSets C n) : LocalSets D m :=
  ⟨⟨x.val.val.map g.val.toEmbedding,(Finset.card_map _).trans (x.val.property.trans sizes)⟩,by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hz
    exact cells ▸ Set.mem_image_of_mem g.val (x.property a ha)⟩

private def pushType {G : Subgroup (Equiv.Perm α)} (g : G) {C D : Set α} {n m : ℕ}
    (cells : g.val '' C=D) (sizes : n=m) : ExteriorSetPalette G C n → ExteriorSetPalette G D m :=
  Quotient.map (pushLocal g cells sizes) (fun _ _ h=>by
    subst D
    exact exteriorSet_translate g h)

/-- The named local-type fibres carry the genuinely transported action:
products and inverses follow from the literal action of the original
group on the underlying finite sets. -/
def actualPaletteTransport {G : Subgroup (Equiv.Perm α)} (h : Γ→*G) (ρ : Γ→*Perm ι)
    (C : ι→Set α) (m : ι→ℕ)
    (hc : ∀g i,(h g).val '' C i=C (ρ g i))
    (hm : ∀g i,m (ρ g i)=m i) :
    PaletteTransport ρ (fun i=>ExteriorSetPalette G (C i) (m i)) where
  push g i j eq := pushType (h g) ((hc g i).trans (congrArg C eq)) ((hm g i).symm.trans (congrArg m eq))
  unit i eq x := by
    induction x using Quotient.inductionOn with
    | _ s =>
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      apply Subtype.ext
      change s.val.val.map (h 1).val.toEmbedding=s.val.val
      rw [map_one]
      exact Finset.map_refl
  comp g k i j l ij jl il x := by
    induction x using Quotient.inductionOn with
    | _ s =>
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      apply Subtype.ext
      change s.val.val.map (h (g*k)).val.toEmbedding=(s.val.val.map (h k).val.toEmbedding).map (h g).val.toEmbedding
      rw [map_mul,Finset.map_map]
      rfl

def ordinaryPaletteTransport (ρ : Γ→*Perm ι) (c : ι→ℕ) (size : ∀g i,c (ρ g i)=c i) :
    PaletteTransport ρ (fun i=>Fin (c i)) where
  push g i _ eq x := x.cast ((size g i).symm.trans (congrArg c eq))
  unit _ _ _ := Fin.ext rfl
  comp _ _ _ _ _ _ _ _ _ := Fin.ext rfl

/-- An orbit injection for the full stabilizer of a concrete support
pattern, using genuine exterior transports and arbitrary nonequivariant
palette bounds. The two separate actions are pushed through the same
finite image by the infinite-group Burnside comparison. -/
noncomputable def actual_stabilizer_palette_embedding [Finite ι] {G : Subgroup (Equiv.Perm α)}
    (h : Γ→*G) (ρ : Γ→*Perm ι) (C : ι→Set α) (m : ι→ℕ)
    (hc : ∀g i,(h g).val '' C i=C (ρ g i)) (hm : ∀g i,m (ρ g i)=m i)
    (K : ℕ→ℕ) (emb : ∀i,ExteriorSetPalette G (C i) (m i)↪ Fin (K (m i))) :
    letI := (actualPaletteTransport h ρ C m hc hm).action
    letI := (ordinaryPaletteTransport ρ (fun i=>K (m i)) (fun g i=>congrArg K (hm g i))).action
    orbitRel.Quotient Γ (∀i,ExteriorSetPalette G (C i) (m i)) ↪
      orbitRel.Quotient Γ (∀i,Fin (K (m i))) := by
  classical
  let F := actualPaletteTransport h ρ C m hc hm
  let O := ordinaryPaletteTransport ρ (fun i=>K (m i)) (fun g i=>congrArg K (hm g i))
  letI := F.action
  letI := O.action
  letI (i : ι) : Finite (ExteriorSetPalette G (C i) (m i)) := Finite.of_injective (emb i) (emb i).injective
  let X := orbitRel.Quotient Γ (∀i,ExteriorSetPalette G (C i) (m i))
  let Y := orbitRel.Quotient Γ (∀i,Fin (K (m i)))
  have cmp : Nat.card X≤Nat.card Y := by
    apply twisted_orbit_count_le_arbitrary_group ρ _ _ emb (fun g i=>congrArg K (hm g i))
    · intro g i
      exact ⟨F.push g i (ρ g i) rfl,fun x=>F.translate_at g x i (ρ g i) rfl⟩
    · intro g x i
      exact congrArg Fin.val (O.translate_at g x i (ρ g i) rfl)
  letI : Fintype X := Fintype.ofFinite _
  letI : Fintype Y := Fintype.ofFinite _
  exact ((Fintype.equivFin X).toEmbedding.trans (Fin.castLEEmb
    (by simpa only [Nat.card_eq_fintype_card] using cmp))).trans (Fintype.equivFin Y).symm.toEmbedding

#print axioms actual_stabilizer_palette_embedding
end KiwiLean.R418
