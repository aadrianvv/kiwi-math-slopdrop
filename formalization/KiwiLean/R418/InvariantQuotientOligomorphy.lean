import KiwiLean.R418.InvariantQuotientRank

/-! Any true invariant congruence quotient has oligomorphic finite tuple ranks and
finitely many actual index-orbit representatives. This treats arbitrary original
congruences rather than only the persistent-patch quotient. -/
namespace KiwiLean.R418
open Finset
universe u
namespace OmegaShell
variable {α:Type u} {G:Subgroup (Equiv.Perm α)}

theorem quotient_tuple_orbits_embed (D:InvariantBlockSystem G) (Q:Subgroup (Equiv.Perm (Quotient D.val)))
    (contain:(classAction D).range≤Q) (n:ℕ) : Nonempty (TupleOrbits Q (Quotient D.val) n ↪ TupleOrbits G α n) := by
  classical
  let β:=Quotient D.val
  let π:=Quotient.mk D.val
  let sel:β↪α:=⟨Quotient.out,fun x y h=>x.out_eq.symm.trans ((congrArg π h).trans y.out_eq)⟩
  let f (o:TupleOrbits Q β n):TupleOrbits G α n:=Quotient.mk _ (o.out.trans sel)
  refine ⟨⟨f,?_⟩⟩
  intro x y he
  obtain ⟨g,hg⟩ := Quotient.exact (show Quotient.mk (MulAction.orbitRel G (Fin n↪α)) (x.out.trans sel)=Quotient.mk _ (y.out.trans sel) from he)
  let h:Q:=⟨classAction D g,contain ⟨g,rfl⟩⟩
  have move:h • y.out=x.out:=by
    ext i
    have H:=congrArg π (DFunLike.congr_fun hg i)
    calc h.val (y.out i)=h.val (π (y.out i).out):=congrArg h.val (y.out i).out_eq.symm
         _ = π (sel (x.out i)):=H
         _ = x.out i:=(x.out i).out_eq
  exact x.out_eq.symm.trans ((Quotient.sound (show MulAction.orbitRel Q (Fin n↪β) x.out y.out from ⟨h,move⟩)).trans y.out_eq)

theorem true_quotient_oligomorphic (D:InvariantBlockSystem G) (Q:Subgroup (Equiv.Perm (Quotient D.val)))
    (contain:(classAction D).range≤Q) (oligo:∀n,Finite (TupleOrbits G α n)) (n:ℕ) :
    Finite (TupleOrbits Q (Quotient D.val) n) := by
  let : Finite (TupleOrbits G α n):=oligo n
  let e:=(quotient_tuple_orbits_embed D Q contain n).some
  exact Finite.of_injective e e.injective

/-- Each real index can be carried to one of this finite set by an *original* element,
not merely by a permutation in the closed quotient image. -/
theorem actual_quotient_representatives [Infinite α] (D:InvariantBlockSystem G)
    (oligo:∀n,Finite (TupleOrbits G α n)) :
    ∃S:Finset (Quotient D.val),∀b,∃r∈S,∃g:G,classAction D g b=r := by
  classical
  let O:=Quotient (actionTupleSetoid G (Fin 1))
  let : Finite O:=finite_assignment_orbits G (Fin 1) (oligo _)
  let : Fintype O:=Fintype.ofFinite _
  let f (o:O):=Quotient.mk D.val (o.out 0)
  refine ⟨univ.image f,?_⟩
  intro b
  let a:Fin 1→α:=fun _=>b.out
  let o:O:=Quotient.mk _ a
  obtain ⟨g,hg,_,hm⟩ := (show MatchOrbit G ∅ o.out a from Quotient.exact (show Quotient.mk _ o.out=Quotient.mk _ a from o.out_eq))
  let h:G:=⟨g,hg⟩
  refine ⟨f o,mem_image_of_mem _ (mem_univ _),h⁻¹,?_⟩
  calc classAction D h⁻¹ b=classAction D h⁻¹ (Quotient.mk D.val b.out):=congrArg _ b.out_eq.symm
       _ = f o:=congrArg (Quotient.mk D.val) (g.symm_apply_eq.mpr (hm 0).symm)

#print axioms true_quotient_oligomorphic
#print axioms actual_quotient_representatives
end OmegaShell
end KiwiLean.R418
