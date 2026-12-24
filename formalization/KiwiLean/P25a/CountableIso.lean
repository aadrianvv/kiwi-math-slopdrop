import KiwiLean.P25a.CountableModels

/-! R407. Back and forth across two countable models of the
complete theory of the original oligomorphic action. -/

namespace KiwiLean.P25a.Agree
open Finset KiwiLean.R418 FirstOrder FirstOrder.Language
open scoped FirstOrder
set_option autoImplicit false

universe u
variable {α M N : Type u} {τ : Type*} {L : Language}
    [L.Structure α] [L.Structure M] [L.Structure N]

private abbrev Piece (L : Language) (M N : Type u) [L.Structure M] [L.Structure N] :=
  {S : Finset (M × N) // Agree L (fun p : S => p.val.1) (fun p : S => p.val.2)}

private theorem from_word {x : τ → M} {y : τ → N} (e : Agree L x y) (S : Finset (M × N))
    (cover : ∀ p : S, ∃ t, x t = p.val.1 ∧ y t = p.val.2) :
    Agree L (fun p : S => p.val.1) (fun p : S => p.val.2) := by
  choose t a b using cover
  have eq := e.pull t
  rwa [show x ∘ t = _ from funext a,show y ∘ t = _ from funext b] at eq

variable [Infinite α] [M ⊨ L.completeTheory α] [N ⊨ L.completeTheory α]
    (oligo : ∀ n, Finite (TupleOrbits (automorphisms L α) α n))
include oligo

private theorem enlarge (S : Piece L M N) (a : M) (d : N) :
    ∃ B : Piece L M N, S ≤ B ∧ ∃ b c, (a,b) ∈ B.val ∧ (c,d) ∈ B.val := by
  classical
  obtain ⟨b,ab⟩ := extend oligo S.property a
  obtain ⟨c,ca⟩ := extend oligo ab.symm d
  let T := insert (c,d) (insert (a,b) S.val)
  refine ⟨⟨T,from_word ca.symm T ?_⟩,(subset_insert _ _).trans (subset_insert _ _),
    b,c,mem_insert_of_mem (mem_insert_self _ _),mem_insert_self _ _⟩
  rintro ⟨p,hp⟩
  rcases mem_insert.mp hp with rfl|e
  · exact ⟨.inr (),rfl,rfl⟩
  rcases mem_insert.mp e with rfl|m
  · exact ⟨.inl (.inr ()),rfl,rfl⟩
  exact ⟨.inl (.inl ⟨p,m⟩),rfl,rfl⟩


theorem countable_iso [Countable M] [Countable N] [Nonempty M] [Nonempty N] :
    Nonempty (M ≃[L] N) := by
  classical
  have empty : Agree L (default : Empty → M) (default : Empty → N) := by
    intro φ
    exact (realize_iff_of_model_completeTheory α M φ).trans
      (realize_iff_of_model_completeTheory α N φ).symm
  let S : Piece L M N := ⟨∅,from_word empty ∅ (by simp)⟩
  let _ : Encodable (M × N) := Encodable.ofCountable _
  let D (p : M × N) : Order.Cofinal (Piece L M N) :=
    ⟨{ B | ∃ b c, (p.1,b) ∈ B.val ∧ (c,p.2) ∈ B.val },by
      intro A
      obtain ⟨B,hB,ok⟩ := enlarge oligo A p.1 p.2
      exact ⟨B,ok,hB⟩⟩
  let u := Order.sequenceOfCofinals S D
  have mono : Monotone u := Order.sequenceOfCofinals.monotone ..
  have left (a : M) : ∃ n b, (a,b) ∈ (u n).val := by
    obtain ⟨b,_,h,_⟩ := Order.sequenceOfCofinals.encode_mem S D (a,Classical.arbitrary N)
    exact ⟨_,b,h⟩
  have right (b : N) : ∃ n a, (a,b) ∈ (u n).val := by
    obtain ⟨_,a,_,h⟩ := Order.sequenceOfCofinals.encode_mem S D (Classical.arbitrary M,b)
    exact ⟨_,a,h⟩
  choose n f hf using left
  choose l d hd using right
  have consistent {a c : M} {b t : N} {i j : ℕ}
      (p : (a,b) ∈ (u i).val) (q : (c,t) ∈ (u j).val) : a = c ↔ b = t :=
    (u (max i j)).property.agree ⟨(a,b),mono (le_max_left ..) p⟩
      ⟨(c,t),mono (le_max_right ..) q⟩
  let g : M ≃ N := _root_.Equiv.ofBijective f
    ⟨fun a b eq => (consistent (hf a) (hf b)).mpr eq,
      fun a => ⟨d a,(consistent (hf (d a)) (hd a)).mp rfl⟩⟩
  have rel {k : ℕ} (R : L.Relations k) (v : Fin k → M) :
      Structure.RelMap R (g ∘ v) ↔ Structure.RelMap R v := by
    obtain ⟨m,hm⟩ := Finite.exists_le (n ∘ v)
    let w (i : Fin k) : (u m).val := ⟨(v i,f (v i)),mono (hm i) (hf (v i))⟩
    have H := (u m).property (R.formula (fun i => Term.var (w i)))
    rw [Formula.realize_rel,Formula.realize_rel] at H
    exact H.symm
  have op {k : ℕ} (R : L.Functions k) (v : Fin k → M) :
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
  exact ⟨{ toEquiv := g
           map_fun' := op
           map_rel' := rel }⟩

#print axioms countable_iso
end KiwiLean.P25a.Agree
