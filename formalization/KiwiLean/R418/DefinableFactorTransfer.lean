import KiwiLean.R418.ActionFactor

/-! On canonical oligomorphic actions any finite-coordinate relation invariant in
a genuine equivariant factor pulls back to one actual source formula by a finite
union of true orbital atoms. Therefore ordinary stability and omission of classical
coding pass to such factors, even with no finite bound on the fibres and even if their
images in the target group are not closed. -/
namespace KiwiLean.R418
open FirstOrder FirstOrder.Language
open scoped FirstOrder
universe u
namespace CanonicalLayers
variable {α β:Type u} {G:Subgroup (_root_.Equiv.Perm α)} {Q:Subgroup (_root_.Equiv.Perm β)}

theorem factor_formula [Infinite α] (oligo:∀n,Finite (TupleOrbits G α n)) (π:α→β) (ρ:G→*Q)
    (comm:∀g:G,∀x,π (g.val x)=(ρ g).val (π x)) {τ:Type} [Fintype τ] (ψ:(actionLanguage Q).Formula τ) :
    ∃φ:(actionLanguage G).Formula τ,∀v:τ→α,φ.Realize v ↔ ψ.Realize (π∘v) := by
  let W:=Quotient (actionTupleSetoid G τ)
  let : Finite W:=finite_assignment_orbits G τ (oligo _)
  let O:Type u:={o:W // ψ.Realize (π∘o.out)}
  have respects (a b:τ→α) (h:MatchOrbit G ∅ a b):ψ.Realize (π∘a) ↔ ψ.Realize (π∘b) := by
    obtain ⟨g,hg,_,hm⟩:=h
    let h:G:=⟨g,hg⟩
    exact (same_formulas_iff_match Q _ _).mpr ⟨(ρ h).val,(ρ h).property,by simp,
      fun i=>(comm h _).symm.trans (congrArg π (hm i))⟩ ψ
  refine ⟨Formula.iSup (fun o:O=>orbitAtom G o.val.out),?_⟩
  intro v
  rw [Formula.realize_iSup]
  constructor
  · rintro ⟨o,good⟩
    exact (respects _ _ ((realize_orbitAtom G _ _).mp good)).mp o.property
  · intro rv
    let o:W:=Quotient.mk _ v
    have moved:MatchOrbit G ∅ o.out v:=Quotient.exact (show Quotient.mk _ o.out=Quotient.mk _ v from o.out_eq)
    let t:O:=⟨o,(respects _ _ moved).mpr rv⟩
    exact ⟨t,(realize_orbitAtom G _ _).mpr moved⟩

theorem Factor.stable_no_coding [Infinite α] [Infinite β] (F:Factor G Q)
    (oligo:∀n,Finite (TupleOrbits G α n)) (qfin:∀n,Finite (TupleOrbits Q β n))
    (stable:TheoryStableByOrder (actionLanguage G) ((actionLanguage G).completeTheory α))
    (nocode:¬TheoryHasCoding (actionLanguage G) ((actionLanguage G).completeTheory α)) :
    TheoryStableByOrder (actionLanguage Q) ((actionLanguage Q).completeTheory β) ∧
    ¬TheoryHasCoding (actionLanguage Q) ((actionLanguage Q).completeTheory β) := by
  classical
  obtain ⟨π,ρ,sur,comm⟩:=F
  let sel:=Function.surjInv sur
  have back (x:β):π (sel x)=x:=Function.rightInverse_surjInv sur x
  let M:=Theory.ModelType.of ((actionLanguage G).completeTheory α) α
  constructor
  · intro k w ψ half
    obtain ⟨φ,reads⟩:=factor_formula oligo π ρ comm ψ
    apply stable k w φ
    intro n
    obtain ⟨b,hb⟩:=tuple_order_in_original Q qfin ψ half n
    choose a ha using hb
    refine ⟨M,fun i=>sel∘a i,fun j=>sel∘b j,?_⟩
    intro i j
    let v:=Sum.elim Fin.elim0 (Sum.elim (sel∘a i) (sel∘b j))
    have ev:π∘v=Sum.elim Fin.elim0 (Sum.elim (a i) (b j)):=by
      funext t; rcases t with x|x|x; exact Fin.elim0 x; exact back _; exact back _
    exact (reads v).trans (ev ▸ ha i j)
  · rintro ⟨p,ψ,h⟩
    obtain ⟨φ,reads⟩:=factor_formula oligo π ρ comm ψ
    apply nocode
    refine ⟨p,φ,?_⟩
    intro m
    obtain ⟨N,t,A,B,C,c⟩:=h m
    obtain ⟨grid⟩:=formula_grid_in_original Q qfin N ψ t A B C c
    refine ⟨M,sel∘grid.params,fun i=>sel∘grid.left i,fun j=>sel∘grid.right j,sel∘grid.cell,?_⟩
    intro i j z
    let v:=gridTuple (sel∘grid.params) (sel∘grid.left i) (sel∘grid.right j) (sel (grid.cell z))
    have ev:π∘v=gridTuple grid.params (grid.left i) (grid.right j) (grid.cell z):=by
      funext u; rcases u with u|u|u|u <;> exact back _
    exact (reads v).trans (ev ▸ grid.detects i j z)

#print axioms factor_formula
#print axioms Factor.stable_no_coding
end CanonicalLayers
end KiwiLean.R418
