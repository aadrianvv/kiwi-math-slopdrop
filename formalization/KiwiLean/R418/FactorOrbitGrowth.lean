import KiwiLean.R418.ActionFactor
import KiwiLean.R418.NormalizedOrbitBounds

/-! Any true onto equivariant factor has no more finite labelled orbit types than
its source, even for an arbitrary (possibly dense) image in the quotient group.
This passes the finite lower-rate hypothesis to the canonical terminal factor. -/
namespace KiwiLean.R418.CanonicalLayers
open Filter
open scoped NNReal ENNReal
universe u
variable {α β:Type u} {G:Subgroup (Equiv.Perm α)} {Q:Subgroup (Equiv.Perm β)}

theorem Factor.tuple_embedding (F:Factor G Q) (n:ℕ):Nonempty (TupleOrbits Q β n↪TupleOrbits G α n) := by
  classical
  obtain ⟨π,ρ,onto,comm⟩:=F
  let sel:β↪α:=⟨Function.surjInv onto,Function.injective_surjInv onto⟩
  have inv (b:β):π (sel b)=b:=Function.rightInverse_surjInv onto b
  let send (o:TupleOrbits Q β n):TupleOrbits G α n:=Quotient.mk _ (o.out.trans sel)
  refine ⟨⟨send,?_⟩⟩
  intro x y he
  obtain ⟨g,hg⟩:=Quotient.exact (show Quotient.mk (MulAction.orbitRel G (Fin n↪α)) (x.out.trans sel)=Quotient.mk _ (y.out.trans sel) from he)
  have mv:ρ g • y.out=x.out:=by
    ext i
    calc (ρ g).val (y.out i)=(ρ g).val (π (sel (y.out i))):=congrArg (ρ g).val (inv _).symm
         _ = π (g.val (sel (y.out i))):=(comm _ _).symm
         _ = π (sel (x.out i)):=congrArg π (DFunLike.congr_fun hg i)
         _ = x.out i:=inv _
  exact x.out_eq.symm.trans ((Quotient.sound (show MulAction.orbitRel Q (Fin n↪β) x.out y.out from ⟨ρ g,mv⟩)).trans y.out_eq)

theorem Factor.labelled_lower_le (F:Factor G Q) (oligo:∀n,Finite (TupleOrbits G α n)):
    liminf (rootRate (tupleOrbitSeq Q β)) atTop≤liminf (rootRate (tupleOrbitSeq G α)) atTop := by
  apply liminf_le_liminf (Eventually.of_forall ?_)
  intro n
  let : Finite (TupleOrbits G α n):=oligo n
  let e:=(F.tuple_embedding n).some
  apply ENNReal.coe_le_coe.mpr
  apply NNReal.rpow_le_rpow _ (by positivity)
  apply div_le_div_of_nonneg_right _ bot_le
  exact_mod_cast Nat.card_le_card_of_injective e e.injective

#print axioms Factor.tuple_embedding
#print axioms Factor.labelled_lower_le
end KiwiLean.R418.CanonicalLayers
