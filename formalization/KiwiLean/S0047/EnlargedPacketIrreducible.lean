import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Character
import TauCeti.RepresentationTheory.Irreducible

/-! The two independent packets are a genuine irreducible representation
of the product of their physical stabilizers. This turns the nonzero map
from the allocated target into a quotient onto their whole tensor product. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open Finset Representation
open scoped TensorProduct Classical
variable {G H V W:Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

def externalPacket (ρ:Representation ℂ G V) (σ:Representation ℂ H W) :
    Representation ℂ (G×H) (V⊗[ℂ]W) :=
  Representation.tprod (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H))

omit [Fintype G] [Fintype H] in
lemma ext_char (ρ:Representation ℂ G V) (σ:Representation ℂ H W) (x:G) (y:H) :
    (externalPacket ρ σ).character (x,y)=ρ.character x*σ.character y:=by
  rw [externalPacket,char_tensor,Pi.mul_apply];rfl

private lemma self_energy (ρ:Representation ℂ G V) [ρ.IsIrreducible] :
    (∑g,ρ.character g*ρ.character g⁻¹)=(Nat.card G:ℂ):=by
  let : Invertible (Nat.card G:ℂ):=invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have E:=char_orthonormal ρ ρ
  rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩] at E
  have C:(Nat.card G:ℂ)≠0:=Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  calc
    _ = (Nat.card G:ℂ)*((Nat.card G:ℂ)⁻¹*∑g,ρ.character g*ρ.character g⁻¹):=by rw [←mul_assoc,mul_inv_cancel₀ C,one_mul]
    _ = _ :=by rw [E,mul_one]

theorem external_irreducible (ρ:Representation ℂ G V) (σ:Representation ℂ H W)
    [ρ.IsIrreducible] [σ.IsIrreducible] : (externalPacket ρ σ).IsIrreducible :=by
  let E:=externalPacket ρ σ
  let : Invertible (Nat.card (G×H):ℂ):=invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have pos:(Nat.card (G×H):ℂ)≠0:=Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have one: (∑z:G×H,E.character z*E.character z⁻¹)=(Nat.card (G×H):ℂ):=by
    rw [Fintype.sum_prod_type,Nat.card_prod,Nat.cast_mul,←self_energy ρ,←self_energy σ,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro g _
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro h _
    change (externalPacket ρ σ).character (g,h)*(externalPacket ρ σ).character (g⁻¹,h⁻¹)=_
    rw [ext_char,ext_char];ring
  have X:=card_inv_mul_sum_char_mul_char_eq_finrank E E
  rw [one,inv_mul_cancel₀ pos] at X
  apply isIrreducible_of_finrank_intertwiningMap_self_eq_one
  exact_mod_cast X.symm

theorem onto_irreducible {I X Y:Type*} [Group I] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {U:Representation ℂ I X} {R:Representation ℂ I Y}
    [R.IsIrreducible] (f:IntertwiningMap U R) (hf:f≠0):Function.Surjective f:=by
  rcases eq_bot_or_eq_top f.range with Z|T
  · have zero:LinearMap.range f.toLinearMap=⊥:=congrArg Subrepresentation.toSubmodule Z
    exact (hf (IntertwiningMap.ext (LinearMap.range_eq_bot.mp zero))).elim
  · exact LinearMap.range_eq_top.mp (congrArg Subrepresentation.toSubmodule T)
#print axioms external_irreducible
#print axioms onto_irreducible
end
end KiwiLean.S0047.ColumnLR
