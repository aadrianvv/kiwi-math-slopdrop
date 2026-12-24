import KiwiLean.R418.InvariantPartitionHeight

/-! Algebraicity and interalgebraicity from a permutation action, without model
classification. A point belongs to the algebraic closure of another iff its orbit
under the true point stabiliser is finite. Equivariant finite-valued correspondences
give a convenient compositional description; they are proved equivalent, not assumed.
Finite pair-orbit rank makes every one-point algebraic closure genuinely finite. -/
namespace KiwiLean.R418
open Finset
universe u
namespace IntrinsicAlgebraicity
variable {α:Type u}

structure Correspondence (G:Subgroup (Equiv.Perm α)) where
  row : α→Finset α
  invariant : ∀g:G,∀x y,g.val y∈row (g.val x) ↔ y∈row x

def Algebraic (G:Subgroup (Equiv.Perm α)) (x y:α) : Prop := ∃R:Correspondence G, y∈R.row x

theorem algebraic_refl (G:Subgroup (Equiv.Perm α)) (x:α):Algebraic G x x := by
  classical
  let R:Correspondence G:=⟨fun a=>{a},by intro g a b; simpa only [mem_singleton] using g.val.injective.eq_iff⟩
  exact ⟨R,mem_singleton_self _⟩

theorem algebraic_image_iff (G:Subgroup (Equiv.Perm α)) (g:G) (x y:α):
    Algebraic G (g.val x) (g.val y) ↔ Algebraic G x y :=
  ⟨fun ⟨R,h⟩=>⟨R,(R.invariant g x y).mp h⟩,fun ⟨R,h⟩=>⟨R,(R.invariant g x y).mpr h⟩⟩

theorem algebraic_trans (G:Subgroup (Equiv.Perm α)) {x y z:α} (one:Algebraic G x y) (two:Algebraic G y z) :
    Algebraic G x z := by
  classical
  obtain ⟨R,xy⟩ := one
  obtain ⟨S,yz⟩ := two
  let T:Correspondence G:=⟨fun a=>(R.row a).biUnion S.row,by
    intro g a b
    constructor
    · intro h
      obtain ⟨v,hv,hb⟩:=mem_biUnion.mp h
      obtain ⟨w,rfl⟩:=g.val.surjective v
      exact mem_biUnion.mpr ⟨w,(R.invariant g a w).mp hv,(S.invariant g w b).mp hb⟩
    · intro h
      obtain ⟨v,hv,hb⟩:=mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨g.val v,(R.invariant g a v).mpr hv,(S.invariant g v b).mpr hb⟩⟩
  exact ⟨T,mem_biUnion.mpr ⟨y,xy,yz⟩⟩

def interalgebraicBlocks (G:Subgroup (Equiv.Perm α)) : InvariantBlockSystem G :=
  ⟨⟨fun x y=>Algebraic G x y ∧ Algebraic G y x,
      fun x=>⟨algebraic_refl G x,algebraic_refl G x⟩,fun h=>h.symm,
      fun h k=>⟨algebraic_trans G h.1 k.1,algebraic_trans G k.2 h.2⟩⟩,
    fun g x y=>and_congr (algebraic_image_iff G g x y) (algebraic_image_iff G g y x)⟩

def fixedOrbit (G:Subgroup (Equiv.Perm α)) (x y:α) : Set α := {z|∃g:G,g.val x=x ∧ g.val y=z}

theorem finite_stabilizer_orbit_iff (G:Subgroup (Equiv.Perm α)) (x y:α) :
    (fixedOrbit G x y).Finite ↔ Algebraic G x y := by
  classical
  constructor
  · intro small
    let edge (a:α):Set α:={b|∃g:G,g.val x=a ∧ g.val y=b}
    have fin (a:α):(edge a).Finite:=by
      by_cases existsMove:∃g:G,g.val x=a
      · obtain ⟨g,ga⟩:=existsMove
        apply (small.image g.val).subset
        rintro b ⟨h,ha,rfl⟩
        refine ⟨(g⁻¹*h).val y,⟨g⁻¹*h,?_,rfl⟩,?_⟩
        · change g.val.symm (h.val x)=x
          exact g.val.symm_apply_eq.mpr (ha.trans ga.symm)
        · exact g.val.apply_symm_apply _
      · apply Set.finite_empty.subset
        rintro b ⟨g,ga,_⟩; exact (existsMove ⟨g,ga⟩).elim
    let R:Correspondence G:=⟨fun a=>(fin a).toFinset,by
      intro g a b
      simp only [Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨h,ha,hb⟩
        refine ⟨g⁻¹*h,?_,?_⟩
        · exact g.val.symm_apply_eq.mpr ha
        · exact g.val.symm_apply_eq.mpr hb
      · rintro ⟨h,ha,hb⟩
        exact ⟨g*h,congrArg g.val ha,congrArg g.val hb⟩⟩
    exact ⟨R,(fin x).mem_toFinset.mpr ⟨1,rfl,rfl⟩⟩
  · rintro ⟨R,h⟩
    apply (R.row x).finite_toSet.subset
    rintro z ⟨g,hx,rfl⟩
    exact hx ▸ (R.invariant g x y).mpr h

/-- All individually finite stabilizer orbits combined are still finite. A single
equivariant finite-valued relation from each genuine pair orbit is enough. -/
theorem finite_point_algebraic_closure [Infinite α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n)) (x:α) : {y|Algebraic G x y}.Finite := by
  classical
  let W:=RepeatedPairOrbits G
  let : Finite W:=finite_assignment_orbits G (Fin 2) (oligo _)
  let O:Type u:={o:W // Algebraic G (o.out 0) (o.out 1)}
  let : Fintype O:=Fintype.ofFinite _
  choose R ok using (fun o:O=>o.property)
  let A:=univ.biUnion (fun o:O=>(R o).row x)
  apply A.finite_toSet.subset
  intro y h
  let v:Fin 2→α:=Fin.cases x (fun _=>y)
  let q:W:=Quotient.mk _ v
  obtain ⟨g,hg,_,hm⟩ := (show MatchOrbit G ∅ q.out v from Quotient.exact (show Quotient.mk _ q.out=Quotient.mk _ v from q.out_eq))
  let a:G:=⟨g,hg⟩
  have xh:g (q.out 0)=x:=hm 0
  have yh:g (q.out 1)=y:=hm 1
  let o:O:=⟨q,(algebraic_image_iff G a _ _).mp (by change Algebraic G (g (q.out 0)) (g (q.out 1)); rwa [xh,yh])⟩
  have use: g (q.out 1)∈(R o).row (g (q.out 0)) := ((R o).invariant a _ _).mpr (ok o)
  exact mem_biUnion.mpr ⟨o,mem_univ _,xh ▸ yh ▸ use⟩

/-- No assumption of a uniform bound or separate algebraicity theory. -/
theorem finite_interalgebraic_classes [Infinite α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n)) (b:Quotient (interalgebraicBlocks G).val):
    Finite {x:α // Quotient.mk (interalgebraicBlocks G).val x=b} := by
  let A:= {y|Algebraic G b.out y}
  let : Finite A:=(finite_point_algebraic_closure G oligo b.out).to_subtype
  let f (x:{x:α // Quotient.mk (interalgebraicBlocks G).val x=b}) : A :=
    ⟨x.val,(show (interalgebraicBlocks G).val.r x.val b.out from Quotient.exact (x.property.trans b.out_eq.symm)).2⟩
  exact Finite.of_injective f (fun x y he=>Subtype.ext (congrArg (fun a:A=>a.val) he))

#print axioms finite_stabilizer_orbit_iff
#print axioms finite_point_algebraic_closure
#print axioms finite_interalgebraic_classes
end IntrinsicAlgebraicity
end KiwiLean.R418
