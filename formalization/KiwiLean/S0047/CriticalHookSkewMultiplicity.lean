import OAI.RepresentationTheory.Saxl.SpechtSubmodule
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! A cyclic skew Specht module has bounded multiplicity: an intertwiner
out of its orbit is determined by the image of one actual skew polytabloid.
This needs neither the Littlewood--Richardson rule nor a lattice-word bijection. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl
noncomputable section

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def generatorEval (ρ : Representation ℂ G V) (v : V) (σ : Representation ℂ G W) :
    Representation.IntertwiningMap (cyclic ρ v).toRepresentation σ →ₗ[ℂ] W where
  toFun f := f ⟨v,mem_cyclic ρ v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem generatorEval_injective (ρ : Representation ℂ G V) (v : V) (σ : Representation ℂ G W) :
    Function.Injective (generatorEval ρ v σ) := by
  intro f h eq
  have E : f ⟨v,mem_cyclic ρ v⟩=h ⟨v,mem_cyclic ρ v⟩ := eq
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  rintro ⟨x,hx⟩
  change x ∈ Submodule.span ℂ (Set.range fun g:G=>ρ g v) at hx
  change f ⟨x,hx⟩=h ⟨x,hx⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩:=hx
    calc
      _ = σ g (f ⟨v,_⟩) := f.isIntertwining _ _ g ⟨v,mem_cyclic ρ v⟩
      _ = σ g (h ⟨v,_⟩) := congrArg (σ g) E
      _ = _ := (h.isIntertwining _ _ g ⟨v,mem_cyclic ρ v⟩).symm
  | zero => change f 0=h 0;simp
  | add x y hx hy ix iy =>
    change f (⟨x,hx⟩+⟨y,hy⟩)=h (⟨x,hx⟩+⟨y,hy⟩)
    rw [map_add,map_add,ix,iy]
  | smul a x hx ix =>
    change f (a • ⟨x,hx⟩)=h (a • ⟨x,hx⟩)
    rw [map_smul,map_smul,ix]

theorem cyclic_hom_le [Module.Finite ℂ W] (ρ : Representation ℂ G V) (v : V)
    (σ : Representation ℂ G W) :
    Module.finrank ℂ (Representation.IntertwiningMap (cyclic ρ v).toRepresentation σ) ≤
        Module.finrank ℂ W :=
  LinearMap.finrank_le_finrank_of_injective (generatorEval_injective ρ v σ)

abbrev SkewTableau (r : ℕ) (θ α : YoungDiagram) := Fin r ≃ ↥(θ.cells \ α.cells)

def skewRow {r : ℕ} {θ α : YoungDiagram} (t : SkewTableau r θ α) :
    Fin r → Fin (θ.colLen 0) := fun i=>⟨(t i).val.1, YoungDiagram.mem_iff_lt_colLen.mp
      (θ.up_left_mem le_rfl (Nat.zero_le _) (Finset.mem_sdiff.mp (t i).property).1)⟩

def skewColumnGroup {r : ℕ} {θ α : YoungDiagram} (t : SkewTableau r θ α) :
    Subgroup (Equiv.Perm (Fin r)) where
  carrier := {g | ∀i,(t (g i)).val.2=(t i).val.2}
  one_mem' := fun _=>rfl
  mul_mem' := fun {g h} hg hh i=>(hg (h i)).trans (hh i)
  inv_mem' := fun {g} hg i=>by simpa using (hg (g⁻¹ i)).symm

/-- Antisymmetrize the actual skew row tabloid over its column group. -/
def skewPolytabloid {r : ℕ} {θ α : YoungDiagram} (t : SkewTableau r θ α) :
    WordSpace r (θ.colLen 0) := by
  classical
  letI:=Fintype.ofFinite (skewColumnGroup t)
  exact ∑g : skewColumnGroup t, (((Equiv.Perm.sign (g : Equiv.Perm (Fin r))) : ℤ) : ℂ) •
    wordRep r (θ.colLen 0) g.val (Pi.single (skewRow t) 1)

def skewSpecht {r : ℕ} {θ α : YoungDiagram} (t : SkewTableau r θ α) :=
  cyclic (wordRep r (θ.colLen 0)) (skewPolytabloid t)

theorem skew_hom_le {r : ℕ} {θ α β : YoungDiagram} (t : SkewTableau r θ α) (b : Tableau r β) :
    Module.finrank ℂ (Representation.IntertwiningMap (skewSpecht t).toRepresentation (spechtRep b)) ≤
      Module.finrank ℂ (Specht b) :=
  cyclic_hom_le _ _ _

#print axioms generatorEval_injective
#print axioms skew_hom_le
end
end KiwiLean.S0047.CriticalHook
