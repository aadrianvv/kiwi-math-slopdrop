import KiwiLean.R412.GuardBudget
import KiwiLean.R412.SearchScriptBehaviour

/-! Preflight and overload are invariant under a surjective reindex of the
tested bins, without making a claim about equality of the random tape, or
assuming that some guess is physically valid. Multiplicity and ordering
are immaterial for these two Boolean tests (not for the output drawing). -/
set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 450000
open Finset
namespace KiwiLean.R412.Perturbation.Exact
open Bump.Exact Shifts.Exact

namespace PanelForms
variable {X E V F K : Type} [Fintype F] [Fintype K] {v e t : ℕ} (p : Form E v e t)
  (tag : X → Bool) (i : V ≃ Fin v) (j : F ≃ Fin e) (l : K ≃ Fin t) {N : Name X E}
  (h : read i j l p tag=N)

include h in
theorem costs_read (S : Signals X E) :
    (∀ f,0 ≤ ((interpret p tag).cuts S).cost f) ↔ (∀ f,0 ≤ (N.cuts S).cost f) := by
  let Q := interpret p tag
  have H := (read_relabel p tag i j l).trans h
  rw [←H]
  change (∀ f,0 ≤ (Q.cuts S).cost f) ↔ ∀ f,0 ≤ (Q.cuts S).cost (j f)
  exact ⟨fun h f => h (j f),fun h f => (congrArg (fun t => 0 ≤ (Q.cuts S).cost t) (j.apply_symm_apply f)) ▸ h (j.symm f)⟩
end PanelForms

namespace Bins
variable {X E A B : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  [Fintype A] [Fintype B] (U : Bins X E A) (V : Bins X E B) (j : A → B)

structure SameGuard : Prop where
  onto : Function.Surjective j
  C : U.C=V.C
  B₀ : U.B=V.B
  bound : U.limit=V.limit
  dist : U.d=V.d
  weight : ∀ a,U.w a=V.w (j a)
  width : ∀ a,U.width a=V.width (j a)
  costs : ∀ a,(∀ f,0 ≤ ((U.names a).cuts U.S).cost f) ↔ (∀ f,0 ≤ ((V.names (j a)).cuts V.S).cost f)
  share : ∀ (l M k : ℕ) (c : Paint X l M) (σ : Slots X E l M → Fin k) (a : A) (x y : X),
    U.share c a σ x y=V.share c (j a) σ x y

variable {U V j} (H : SameGuard U V j)
include H

theorem SameGuard.permit_eq (l M k : ℕ) : U.permit l M k=V.permit l M k := by
  apply Bool.eq_iff_iff.mpr
  simp only [permit,decide_eq_true_iff,H.dist,H.B₀,H.C,H.width,H.weight,H.costs]
  apply and_congr_right'
  apply and_congr_right'
  apply and_congr_right'
  exact ⟨fun t b => by obtain ⟨a,rfl⟩ := H.onto b; exact t a,fun t a => t (j a)⟩

theorem SameGuard.crowded_eq {l M k : ℕ} (c : Paint X l M) (σ : Slots X E l M → Fin k) :
    U.crowded c σ=V.crowded c σ := by
  have sums (a : A) (x : X) : bill (U.w a) (U.share c a) σ x=bill (V.w (j a)) (V.share c (j a)) σ x := by
    apply sum_congr rfl
    intro z _
    rw [H.share l M k c σ a x z,H.weight]
  apply Bool.eq_iff_iff.mpr
  simp only [crowded,Perturbation.Exact.over,decide_eq_true_iff,sums,H.bound]
  constructor
  · rintro ⟨a,x,ha⟩; exact ⟨j a,x,ha⟩
  rintro ⟨b,x,hb⟩
  obtain ⟨a,rfl⟩ := H.onto b
  exact ⟨a,x,hb⟩

#print axioms SameGuard.permit_eq
#print axioms SameGuard.crowded_eq
end Bins
end KiwiLean.R412.Perturbation.Exact
