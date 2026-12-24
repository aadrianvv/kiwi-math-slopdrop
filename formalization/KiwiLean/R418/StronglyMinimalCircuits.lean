import KiwiLean.R418.StronglyMinimalTransport
import KiwiLean.R418.GenericCorrespondenceGrid

/-! A true strongly minimal algebraic circuit over an arbitrary named base produces
one fixed canonical ternary formula coding arbitrarily large rectangular arrays.
Thus finite lower normalized growth forces disintegrated real algebraic closure,
not merely a finite number of pair orbits. -/
namespace KiwiLean.R418.StronglyMinimalAction
open Filter Finset
variable {α : Type*} (G : Subgroup (Equiv.Perm α))

def triple (D:Finset α) (a b z x y t:α) := ∃g:G,Fixes G D g ∧ g.val a=x ∧ g.val b=y ∧ g.val z=t

private theorem triple_formula (D:Finset α) (a b z:α) :
    ∃ (p:ℕ) (u:Fin p→α) (φ:(actionLanguage G).Formula (GridVariables p 1 1)),∀x y t,
      φ.Realize (gridTuple u (fun _=>x) (fun _=>y) t) ↔ triple G D a b z x y t := by
  classical
  let e:=Fintype.equivFin D
  let u : Fin (Fintype.card D)→α := fun i=>(e.symm i).val
  let v:=gridTuple u (fun _:Fin 1=>a) (fun _:Fin 1=>b) z
  refine ⟨_,u,orbitAtom G v,?_⟩
  intro x y t; rw [realize_orbitAtom]
  constructor
  · rintro ⟨g,hg,_,move⟩
    refine ⟨⟨g,hg⟩,?_,move (.inr (.inl 0)),move (.inr (.inr (.inl 0))),move (.inr (.inr (.inr ())))⟩
    intro v hv; have h:=move (.inl (e ⟨v,hv⟩)); change g (u (e ⟨v,hv⟩))=u (e ⟨v,hv⟩) at h
    simpa [u] using h
  · rintro ⟨g,fg,ha,hb,hz⟩
    refine ⟨g.val,g.property,by simp,?_⟩
    rintro (d|i|j|_); exact fg _ (e.symm d).property; exact ha; exact hb; exact hz

/-- Genuine circuit ⇒ quotient-independent explosion of both finite coloured arrays
and the complete normalized *labelled* lower growth. -/
theorem ternary_circuit_implies_top [Infinite α] [DecidableEq α] (oligo:∀n,Finite (TupleOrbits G α n))
    (sm:OneGenericOrbit G) (D:Finset α) (a b z:α) (a0:¬Alg G D a) (b0:¬Alg G (insert a D) b)
    (za:¬Alg G (insert a D) z) (zb:¬Alg G (insert b D) z) (dep:Alg G (insert a (insert b D)) z) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop=⊤ := by
  classical
  let R:=triple G D a b z
  have da : Alg G (insert z (insert b D)) a := alg_exchange G sm (insert b D) a z zb dep
  have db : Alg G (insert z (insert a D)) b := alg_exchange G sm (insert a D) b z za (by simpa only [Finset.insert_comm b a] using dep)
  have forward {x y t} (h:R x y t) : Alg G (insert x (insert y D)) t := by
    obtain ⟨g,fg,rfl,rfl,rfl⟩ := h; exact (alg_transport_two G D g fg a b z).mpr dep
  have right {x y t} (h:R x y t) : Alg G (insert t (insert x D)) y := by
    obtain ⟨g,fg,rfl,rfl,rfl⟩ := h; exact (alg_transport_two G D g fg z a b).mpr db
  have left {x y t} (h:R x y t) : Alg G (insert t (insert y D)) x := by
    obtain ⟨g,fg,rfl,rfl,rfl⟩ := h; exact (alg_transport_two G D g fg z b a).mpr da
  obtain ⟨p,u,φ,recognize⟩ := triple_formula G D a b z
  apply generic_correspondence_implies_top G oligo φ u (fun x _=>x) (fun y _=>y) id R recognize
  intro m
  obtain ⟨r,gen,ind⟩ := generic_rows G sm D m
  refine ⟨r,?_,fun i y=>(finite_algebraic_closure G sm _).subset (fun _ yes=>forward yes),
    fun i t=>(finite_algebraic_closure G sm _).subset (fun _ yes=>right yes),?_⟩
  · intro i
    apply (finite_algebraic_closure G sm (insert (r i) D)).subset
    intro y no; by_contra free
    obtain ⟨g,fg,ga⟩ := generic_pair_match G sm a0 (gen i)
    have gb : ¬Alg G (insert (r i) D) (g.val b) := by rw [←ga]; exact (alg_transport_one G D g fg a b).not.mpr b0
    obtain ⟨h,fh,hb⟩ := generic_pair_match G sm gb free
    refine no ⟨(h*g).val z,h*g,fixes_mul G (fixes_of_subset G fh (subset_insert _ _)) fg,?_,hb,rfl⟩
    exact (congrArg h.val ga).trans (fh _ (mem_insert_self _ _))
  · intro i j ij
    apply (finite_algebraic_closure G sm (insert (r j) (insert (r i) D))).subset
    rintro y ⟨t,t1,t2⟩
    have tdep : Alg G (insert y (insert (r i) D)) t := by simpa only [Finset.insert_comm y (r i)] using forward t1
    have use : Alg G (insert t (insert y (insert (r i) D))) (r j) := alg_mono G (by
      intro d hd; simp only [mem_insert] at hd ⊢; tauto) (left t2)
    exact alg_exchange G sm (insert (r i) D) y (r j) (ind i j ij) (alg_trans G tdep use)

/-- Binary elimination of all genuine circuit dependencies, with arbitrary named
parameters in the base and without assuming a matroid or algebraic exchange as input. -/
theorem no_two_point_dependence [Infinite α] [DecidableEq α] (oligo:∀n,Finite (TupleOrbits G α n))
    (sm:OneGenericOrbit G) (finite:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (D:Finset α) (a b z:α) (h:Alg G (insert a (insert b D)) z) : Alg G (insert a D) z ∨ Alg G (insert b D) z := by
  by_contra! no
  have a0 : ¬Alg G D a := fun e=>no.2 (alg_trans G (alg_mono G (subset_insert _ _) e) h)
  have b0 : ¬Alg G (insert a D) b := fun e=>no.1 (alg_trans G e (by simpa only [Finset.insert_comm b a] using h))
  exact finite (ternary_circuit_implies_top G oligo sm D a b z a0 b0 no.1 no.2 h)

/-- Under finite lower normalised growth, algebraicity over *any* finite set is
already unary (or algebraicity over the empty set). -/
theorem finite_rate_disintegrated [Infinite α] [DecidableEq α] (oligo:∀n,Finite (TupleOrbits G α n))
    (sm:OneGenericOrbit G) (finite:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (D:Finset α) (z:α) (h:Alg G D z) : Alg G ∅ z ∨ ∃x∈D,Alg G {x} z := by
  classical
  have thin (S:Finset α) : ∀a:α, Alg G (insert a S) z → Alg G {a} z ∨ ∃b∈S,Alg G {b} z := by
    induction S using Finset.induction_on with
    | empty => intro a e; exact Or.inl (by simpa using e)
    | @insert b S _ ih =>
      intro a use
      rcases no_two_point_dependence G oligo sm finite S a b z use with u|u
      · rcases ih a u with yes|⟨x,hx,yes⟩; exact Or.inl yes; exact Or.inr ⟨x,mem_insert_of_mem hx,yes⟩
      · rcases ih b u with yes|⟨x,hx,yes⟩; exact Or.inr ⟨b,mem_insert_self _ _,yes⟩; exact Or.inr ⟨x,mem_insert_of_mem hx,yes⟩
  by_cases e:D=∅
  · exact Or.inl (e ▸ h)
  · obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr e
    have w : insert a (D.erase a)=D := insert_erase ha
    rcases thin (D.erase a) a (by rw [w]; exact h) with u|⟨b,hb,u⟩
    · exact Or.inr ⟨a,ha,u⟩
    · exact Or.inr ⟨b,(mem_erase.mp hb).2,u⟩

#print axioms ternary_circuit_implies_top
#print axioms finite_rate_disintegrated
end KiwiLean.R418.StronglyMinimalAction
