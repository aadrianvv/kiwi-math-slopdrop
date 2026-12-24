import KiwiLean.R418.StronglyMinimalOrbitGeometry

/-! Logical strong minimality on the canonical structure is not an implicit action
axiom. Finite named singleton-orbit types, each defined by one genuine orbit atom,
show that ordinary finite/cofinite definability supplies the cofinite orbit used
in the algebraic geometry arguments. -/
namespace KiwiLean.R418.StronglyMinimalAction
open Finset
variable {α : Type*} (G : Subgroup (Equiv.Perm α))

def FiniteCofiniteUnary : Prop := ∀(p:ℕ) (u:Fin p→α) (φ:(actionLanguage G).Formula (Fin p ⊕ Fin 1)),
  let U := {x : α | φ.Realize (Sum.elim u (fun _:Fin 1=>x))}; U.Finite ∨ Uᶜ.Finite

private theorem same_named_atom {p:ℕ} (u:Fin p→α) (a x:α):
    (orbitAtom G (Sum.elim u (fun _:Fin 1=>a))).Realize (Sum.elim u (fun _:Fin 1=>x)) ↔
      Quotient.mk (namedTupleSetoid G u (Fin 1)) (fun _=>x) = Quotient.mk _ (fun _=>a) := by
  let v : Fin 1→α:=fun _=>a
  let w : Fin 1→α:=fun _=>x
  have t:= (realize_orbitAtom G (Sum.elim u v) (Sum.elim u w)).trans (match_after_naming G u v w)
  exact t.trans ⟨fun h=>(Quotient.sound (s:=namedTupleSetoid G u (Fin 1)) h).symm,
    fun h=>Quotient.exact h.symm⟩

/-- The first-order finite/cofinite assumption is checked with all real named tuples.
Oligomorphy supplies an infinite singleton orbit over each base; its complement is
then genuinely finite by unary definability. -/
theorem oneGenericOrbit_of_unary [Infinite α] (oligo:∀n,Finite (TupleOrbits G α n))
    (logical:FiniteCofiniteUnary G) : OneGenericOrbit G := by
  classical
  intro D
  let e:=Fintype.equivFin D
  let u : Fin (Fintype.card D)→α := fun i=>(e.symm i).val
  have allD : parameterEntries u=D := by
    ext x; constructor
    · intro hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact (e.symm i).property
    · intro hx
      have z := mem_image_of_mem u (mem_univ (e ⟨x,hx⟩)); simpa [u,parameterEntries] using z
  let O := Quotient (namedTupleSetoid G u (Fin 1))
  let : Finite O := finite_named_orbits G u (Fin 1) oligo
  let q (x:α) : O := Quotient.mk _ (fun _=>x)
  have orbit (x y:α) : q x=q y ↔ y∈over G D x := by
    constructor
    · intro h
      obtain ⟨g,hg,fg,move⟩ := Quotient.exact h
      exact ⟨⟨g,hg⟩,fun v hv=>fg v (by rwa [allD]),move 0⟩
    · rintro ⟨g,fg,move⟩
      exact Quotient.sound ⟨g.val,g.property,fun v hv=>fg v (allD ▸ hv),fun _=>move⟩
  have existsInfinite : ∃o:O,{x:α | q x=o}.Infinite := by
    by_contra! h
    have U := Set.finite_iUnion h
    exact Set.infinite_univ (U.subset (fun x _=>Set.mem_iUnion.mpr ⟨q x,rfl⟩))
  obtain ⟨o,large⟩ := existsInfinite
  obtain ⟨a,atA⟩ := large.nonempty
  let v : Fin 1→α := fun _=>a
  let φ := orbitAtom G (Sum.elim u v)
  have den (x:α): φ.Realize (Sum.elim u (fun _:Fin 1=>x)) ↔ q x=o := by
    have e:q a=o:=atA
    exact (same_named_atom G u a x).trans ⟨fun h=>h.trans e,fun h=>h.trans e.symm⟩
  rcases logical _ u φ with yes|yes
  · exact (large (yes.subset (fun x hx=>(den x).mpr hx))).elim
  · have small : {x:α | q x=o}ᶜ.Finite := yes.subset (fun x hx h=>hx ((den x).mp h))
    refine ⟨small.toFinset,?_⟩
    intro x hx y hy; apply (orbit x y).mp
    have xx : q x=o := by_contra (fun he=>hx (small.mem_toFinset.mpr he))
    have yy : q y=o := by_contra (fun he=>hy (small.mem_toFinset.mpr he))
    exact xx.trans yy.symm

#print axioms oneGenericOrbit_of_unary
end KiwiLean.R418.StronglyMinimalAction
