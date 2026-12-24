import KiwiLean.P25a.OrbitTypes

/-! R407. Back and forth on finite elementary correspondences in
a countable first-order structure. Complete types characterize actual
automorphism orbits, including when coordinates repeat. -/

namespace KiwiLean.P25a.SameType
open Finset KiwiLean.R418 FirstOrder FirstOrder.Language
open scoped FirstOrder
set_option autoImplicit false

variable {α τ : Type*} {L : Language} [L.Structure α]

private abbrev Piece (L : Language) (M : Type*) [L.Structure M] :=
  {S : Finset (M × M) // SameType L (fun p : S => p.val.1) (fun p : S => p.val.2)}

private theorem from_word {x y : τ → α} (e : SameType L x y) (S : Finset (α × α))
    (cover : ∀ p : S, ∃ t, x t = p.val.1 ∧ y t = p.val.2) :
    SameType L (fun p : S => p.val.1) (fun p : S => p.val.2) := by
  choose t a b using cover
  have eq := e.pull t
  rwa [show x ∘ t = _ from funext a,show y ∘ t = _ from funext b] at eq

variable [Infinite α] (oligo : ∀ n, Finite (TupleOrbits (automorphisms L α) α n))
include oligo

private theorem enlarge (S : Piece L α) (a : α) :
    ∃ B : Piece L α, S ≤ B ∧ ∃ b c, (a,b) ∈ B.val ∧ (c,a) ∈ B.val := by
  classical
  obtain ⟨b,ab⟩ := extend oligo S.property a
  obtain ⟨c,ca⟩ := extend oligo ab.symm a
  let T := insert (c,a) (insert (a,b) S.val)
  refine ⟨⟨T,from_word ca.symm T ?_⟩,(subset_insert _ _).trans (subset_insert _ _),
    b,c,mem_insert_of_mem (mem_insert_self _ _),mem_insert_self _ _⟩
  rintro ⟨p,hp⟩
  rcases mem_insert.mp hp with rfl|e
  · exact ⟨.inr (),rfl,rfl⟩
  rcases mem_insert.mp e with rfl|m
  · exact ⟨.inl (.inr ()),rfl,rfl⟩
  exact ⟨.inl (.inl ⟨p,m⟩),rfl,rfl⟩

private theorem exhaust [Countable α] (S : Piece L α) :
    ∃ u : ℕ → Piece L α, Monotone u ∧ u 0 = S ∧
      ∀ a : α, ∃ n b c, (a,b) ∈ (u n).val ∧ (c,a) ∈ (u n).val := by
  classical
  let : Encodable α := Encodable.ofCountable _
  let D (a : α) : Order.Cofinal (Piece L α) :=
    ⟨{ B | ∃ b c, (a,b) ∈ B.val ∧ (c,a) ∈ B.val },by
      intro A
      obtain ⟨B,hB,ok⟩ := enlarge oligo A a
      exact ⟨B,ok,hB⟩⟩
  exact ⟨Order.sequenceOfCofinals S D,Order.sequenceOfCofinals.monotone ..,rfl,
    fun a => ⟨_,Order.sequenceOfCofinals.encode_mem S D a⟩⟩

variable [Countable α]

theorem transport [Fintype τ] {x y : τ → α} (e : SameType L x y) :
    MatchOrbit (automorphisms L α) ∅ x y := by
  classical
  let F := univ.image fun i => (x i,y i)
  let S : Piece L α := ⟨F,from_word e F (by
    rintro ⟨p,hp⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨i,rfl,rfl⟩)⟩
  obtain ⟨u,mono,base,all⟩ := exhaust oligo S
  choose n f d hf hd using all
  have consistent {a b c t : α} {i j : ℕ}
      (p : (a,b) ∈ (u i).val) (q : (c,t) ∈ (u j).val) : a = c ↔ b = t :=
    (u (max i j)).property.agree ⟨(a,b),mono (le_max_left ..) p⟩
      ⟨(c,t),mono (le_max_right ..) q⟩
  let g : _root_.Equiv.Perm α := _root_.Equiv.ofBijective f
    ⟨fun a b eq => (consistent (hf a) (hf b)).mpr eq,
      fun a => ⟨d a,(consistent (hf (d a)) (hd a)).mp rfl⟩⟩
  have rel {k : ℕ} (R : L.Relations k) (v : Fin k → α) :
      Structure.RelMap R (g ∘ v) ↔ Structure.RelMap R v := by
    obtain ⟨m,hm⟩ := Finite.exists_le (n ∘ v)
    let w (i : Fin k) : (u m).val := ⟨(v i,f (v i)),mono (hm i) (hf (v i))⟩
    have H := (u m).property (R.formula (fun i => Term.var (w i)))
    rw [Formula.realize_rel,Formula.realize_rel] at H
    exact H.symm
  have op {k : ℕ} (R : L.Functions k) (v : Fin k → α) :
      g (Structure.funMap R v) = Structure.funMap R (g ∘ v) := by
    let a := Structure.funMap R v
    obtain ⟨l,hl⟩ := Finite.exists_le (n ∘ v)
    let m := max (n a) l
    let p : (u m).val := ⟨(a,f a),mono (le_max_left ..) (hf a)⟩
    let w (i : Fin k) : (u m).val :=
      ⟨(v i,f (v i)),mono ((hl i).trans (le_max_right ..)) (hf (v i))⟩
    have H := (u m).property ((Term.var p).equal
      (Term.func R (fun i => Term.var (w i))))
    rw [Formula.realize_equal,Formula.realize_equal] at H
    exact H.mp rfl
  let E : α ≃[L] α := { toEquiv := g
                        map_fun' := op
                        map_rel' := rel }
  refine ⟨g,⟨E,rfl⟩,by simp,fun i => ?_⟩
  apply (consistent (hf (x i)) (j := 0) (t := y i) (c := x i) ?_).mp rfl
  rw [base]
  exact mem_image_of_mem (fun j => (x j,y j)) (mem_univ i)

/-- A finite disjunction of isolated types defines any invariant
test with its specified parameter tuple in the original language. -/
theorem define_test {β : Type*} [Fintype β] [Fintype τ]
    (b : β → α) (R : (τ → α) → Prop)
    (inv : ∀ x y, MatchOrbit (automorphisms L α) (parameterEntries b) x y → (R x ↔ R y)) :
    ∃ φ : L.Formula (β ⊕ τ), ∀ v, φ.Realize (Sum.elim b v) ↔ R v := by
  classical
  let G := automorphisms L α
  let O := Quotient (namedTupleSetoid G b τ)
  let _ : Finite O := finite_named_orbits G b τ oligo
  let P := {o : O // R o.out}
  choose t pos force using fun q : P => isolate oligo (Sum.elim b q.val.out)
  refine ⟨Formula.iSup t,fun v => ?_⟩
  rw [Formula.realize_iSup]
  constructor
  · rintro ⟨q,hq⟩
    have move := transport oligo (force q _ hq)
    exact (inv _ _ ((match_after_naming G b _ _).mp move)).mp q.property
  · intro rv
    let q : O := Quotient.mk _ v
    have m : MatchOrbit G (parameterEntries b) q.out v := Quotient.exact
      (show Quotient.mk (namedTupleSetoid G b τ) q.out = Quotient.mk _ v from q.out_eq)
    let p : P := ⟨q,(inv _ _ m).mpr rv⟩
    exact ⟨p,(of_match ((match_after_naming G b _ _).mpr m) (t p)).mp (pos p)⟩

#print axioms transport
#print axioms define_test
end KiwiLean.P25a.SameType
