import KiwiLean.R412.JunctionTable

/-!
# R412: the port bits require no auxiliary vertex oracle

Read the two endpoints of every named edge. Test adjacency to a
second distinct edge by comparing their side vectors. This covers
every internal vertex and does not require an enumeration or an
equality oracle on the abstract chart vertex set.
-/

set_option autoImplicit false
namespace KiwiLean.R412

namespace SplitTree

variable {V F : Type*} [Fintype F] (Q : SplitTree V F)

def sameQ (x y : V) := decide (∀ e, Q.side e x = Q.side e y)

lemma sameQ_iff (x y : V) : Q.sameQ x y = true ↔ x = y := by
  rw [sameQ,decide_eq_true_iff]
  constructor
  · intro h
    by_contra hn
    obtain ⟨e,_,he⟩ := Q.step_towards hn
    exact he (h e)
  rintro rfl e
  rfl

def meetsQ (f : F) (v : V) := Q.sameQ (Q.u f) v || Q.sameQ (Q.v f) v

lemma meetsQ_iff (f : F) (v : V) : Q.meetsQ f v = true ↔ Q.touches f v := by
  rw [meetsQ,Bool.or_eq_true,Q.sameQ_iff,Q.sameQ_iff,touches]

end SplitTree

namespace Routing.Scheme.Catalogue.Junctions

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [Fintype B] [DecidableEq X] [DecidableEq E] {C : R.Catalogue} (N : C.Junctions)

def flags (e : E) (x : X) :=
  decide (∃ (c : B) (f : (C.panel c).F) (w : Bool),
    let P := (C.panel c)
    let v := if w then P.S.cut.v f else P.S.cut.u f
    P.S.name f = e ∧ N.node c v = x ∧
      ∃ g, P.S.name g ≠ e ∧ P.S.cut.meetsQ g v = true)

theorem flags_iff (e : E) (x : X) : N.flags e x = true ↔ N.onPort e x := by
  simp only [flags,decide_eq_true_iff,SplitTree.meetsQ_iff]
  constructor
  · rintro ⟨c,f,b,rfl,rfl,g,hg,ht⟩
    let P := C.panel c
    let v := if b then P.S.cut.v f else P.S.cut.u f
    have hf : P.S.cut.touches f v := by
      unfold v
      split
      · exact .inr rfl
      exact .inl rfl
    exact ⟨c,v,⟨g,f,fun he => hg (congrArg P.S.name he),ht,hf⟩,rfl,f,hf,rfl⟩
  rintro ⟨c,v,⟨g,h,hne,hg,hh⟩,rfl,f,hf,rfl⟩
  have he : ∃ k, (C.panel c).S.name k ≠ (C.panel c).S.name f ∧
      (C.panel c).S.cut.touches k v := by
    by_cases hgf : g = f
    · exact ⟨h,fun hk => hne (hgf.trans ((C.panel c).S.name.injective hk).symm),hh⟩
    exact ⟨g,fun hk => hgf ((C.panel c).S.name.injective hk),hg⟩
  rcases hf with rfl|rfl
  · exact ⟨c,f,false,rfl,rfl,he⟩
  exact ⟨c,f,true,rfl,rfl,he⟩

#print axioms flags_iff
end Routing.Scheme.Catalogue.Junctions
end KiwiLean.R412
