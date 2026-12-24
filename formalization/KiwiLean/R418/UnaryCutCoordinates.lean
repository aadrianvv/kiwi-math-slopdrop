import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.SingletonCut

/-! Read a single actual scalar and a finite tuple-array together with named constants in
one fixed finite-arity canonical atom. Its truth is exactly transport by the *real* group,
not transport in the ambient sort of tuple symbols. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*}
namespace UnaryCutCoordinates
abbrev Addresses (D : Finset α) (n w : ℕ) := Fin D.card ⊕ (Fin n × Fin w)
abbrev Width (D : Finset α) (n w : ℕ) := Fintype.card (Addresses D n w)

noncomputable def mark {n w : ℕ} (D : Finset α) (I : ι→Fin w→α) (p : Fin n→ι) : Fin (Width D n w)→α :=
  Sum.elim (fun t=>(D.equivFinOfCardEq rfl).symm t |>.val) (fun jl=>I (p jl.1) jl.2) ∘ (Fintype.equivFin (Addresses D n w)).symm

def word {k : ℕ} (y:α) (p:Fin k→α) : Fin 0 ⊕ Fin k ⊕ Fin 1→α :=
  Sum.elim Fin.elim0 (Sum.elim p (fun _=>y))

/-- The selected word, permanent parameters, and scalar are matched simultaneously. -/
theorem match_word (G : Subgroup (Equiv.Perm α)) {n w:ℕ} (D:Finset α) (I:ι→Fin w→α)
    (x z:α) (p q:Fin n→ι) :
    MatchOrbit G ∅ (word x (mark D I p)) (word z (mark D I q)) ↔
    ∃g:G,g.val x=z ∧ (∀a∈D,g.val a=a) ∧ ∀j l,g.val (I (p j) l)=I (q j) l := by
  let e := Fintype.equivFin (Addresses D n w)
  let d := D.equivFinOfCardEq rfl
  have low (p:Fin n→ι) (s:Fin D.card) : mark D I p (e (Sum.inl s))=(d.symm s).val := by
    change (Sum.elim _ _ (e.symm (e (Sum.inl s))))=_
    rw [e.symm_apply_apply]; rfl
  have high (p:Fin n→ι) (j:Fin n) (l:Fin w) : mark D I p (e (Sum.inr (j,l)))=I (p j) l := by
    change (Sum.elim _ _ (e.symm (e (Sum.inr (j,l)))))=_
    rw [e.symm_apply_apply]; rfl
  constructor
  · rintro ⟨g,hg,_,hm⟩
    refine ⟨⟨g,hg⟩,hm (Sum.inr (Sum.inr 0)),?_,?_⟩
    · intro a ha
      let a' : D := ⟨a,ha⟩
      have H := hm (Sum.inr (Sum.inl (e (Sum.inl (d a')))))
      change g (mark D I p (e (Sum.inl (d a'))))=mark D I q (e (Sum.inl (d a'))) at H
      rw [low,low,d.symm_apply_apply] at H; exact H
    · intro j l
      have H := hm (Sum.inr (Sum.inl (e (Sum.inr (j,l)))))
      change g (mark D I p (e (Sum.inr (j,l))))=mark D I q (e (Sum.inr (j,l))) at H
      rwa [high,high] at H
  · rintro ⟨g,gx,gd,gm⟩
    refine ⟨g.val,g.property,by simp,?_⟩
    rintro (t|s|t)
    · exact Fin.elim0 t
    · change g.val (mark D I p s)=mark D I q s
      obtain ⟨b,rfl⟩ := e.surjective s
      rcases b with d'|⟨j,l⟩
      · rw [low,low]; exact gd _ (d.symm d').property
      · rw [high,high]; exact gm j l
    · exact gx

theorem match_named (G : Subgroup (Equiv.Perm α)) {n w:ℕ} (D:Finset α) (I:ι→Fin w→α)
    (y:α) (p q:Fin n→ι) :
    MatchOrbit (pointTupleAction G D w) {Sum.inl y} (fun j=>Sum.inr (I (p j))) (fun j=>Sum.inr (I (q j))) ↔
    MatchOrbit G ∅ (word y (mark D I p)) (word y (mark D I q)) := by
  rw [match_word]; constructor
  · rintro ⟨_,⟨g,⟨hg,fix⟩,rfl⟩,fy,move⟩
    exact ⟨⟨g,hg⟩,Sum.inl_injective (fy (.inl y) (mem_singleton_self _)),fix,fun j l=>congrFun (Sum.inr_injective (move j)) l⟩
  · rintro ⟨g,gy,gd,gm⟩
    refine ⟨pointTuplePerm w g.val,⟨g.val,⟨g.property,gd⟩,rfl⟩,?_,fun j=>congrArg Sum.inr (funext (gm j))⟩
    intro z hz; rw [mem_singleton.mp hz]; exact congrArg Sum.inl gy

#print axioms match_named
end UnaryCutCoordinates
end KiwiLean.R418
