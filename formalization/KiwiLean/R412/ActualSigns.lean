import KiwiLean.R412.ShortColours
import KiwiLean.R412.MarkOrder

/-!
# R412: the geometric witness for graph-only recovery

Every collar lies on the original samples with a forced common
coordinate. This yields an actual Witness, so the deterministic
sign rule admits a consistent global labelling and preserves
the exact prescribed tags on all auxiliary vertices.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

variable {C : Type*} {S : Finset E} {J : ℝ} {R : H.Readout O p F D}

namespace Shades

variable (A : H.Shades S C) (M : ∀ l : Long S, R.Marks l.val J)

variable {h i : ℕ} {T : Host Z E}
  {z : V ⊕ ↥(H.deleted O.length S) → Z}
  {B : H.Bent O S h T (fun x => z (.inl x))}
  (W : Posts.Owners M B)

variable [Fintype E] (hc : H.Whole)

omit [Fintype E] in
theorem at_old (l : Long S) (k : Fin 3) (x : X) :
    gd W.source ((A.tests M).mark (l,k)) (.inl x) =
      gd G ((M l).mark (Posts.throat k)) x := by
  change gd W.source (.inl _) _ = _
  rw [gd,W.old_dist]
  rfl

include hc

theorem in_patch (l : Long S) (k : Fin 3) {x : X ⊕ H.Pegs O.length S}
    (hx : gd W.source ((A.tests M).mark (l,k)) x ≤ 2000*D) :
    ∃ a : X, x = .inl a ∧ gd G ((M l).mark (Posts.throat k)) a ≤ 2000*D := by
  rcases x with x|a
  · rw [A.at_old M W] at hx
    exact ⟨_,rfl,hx⟩
  have hh : 2000*D ≤ 500*J := by linarith [(M l).large,R.positive]
  exact ((W.far hc l k a).not_ge (hx.trans hh)).elim

def patch (l : Long S) (k : Fin 3) : Patch W.source D ((A.tests M).mark (l,k)) := by
  let P := R.patch (M l).large ((M l).onEdge (Posts.throat k)) ((M l).remote (Posts.throat k))
  refine ⟨Sum.elim R.pos (fun _ => 0),?_,?_⟩
  · intro u v hu hv he
    obtain ⟨a,rfl,ha⟩ := A.in_patch M W hc l k hu
    obtain ⟨b,rfl,hb⟩ := A.in_patch M W hc l k hv
    exact P.step _ _ ha hb he
  intro u v hu hv he
  obtain ⟨a,rfl,ha⟩ := A.in_patch M W hc l k hu
  obtain ⟨b,rfl,hb⟩ := A.in_patch M W hc l k hv
  rw [gd,W.old_dist]
  exact P.inverse _ _ ha hb he

theorem witness :
    Nonempty ((A.tests M).Witness W.source D (A.table M)) := by
  refine ⟨⟨fun l => A.patch M W hc l.1 l.2,?_,?_,?_,?_,?_,A.crossing M W hc⟩⟩
  · rintro ⟨l,k⟩ ⟨f,j⟩ hn
    change 200*D < gd W.source (.inl _) (.inl _)
    rw [gd,W.old_dist]
    exact lt_of_le_of_lt (by linarith [(M l).large,R.positive])
      (Posts.seams M (l,k) (f,j) hn)
  · rintro ⟨l,k⟩
    change 1000*D ≤ gd W.source (.inl _) (.inl _)
    rw [gd,W.old_dist]
    exact ((M l).gap _).1
  · rintro ⟨l,k⟩
    change gd W.source (.inl _) (.inl _) ≤ 1010*D
    rw [gd,W.old_dist]
    exact ((M l).gap _).2.le
  · rintro ⟨l,k⟩
    exact ((M l).ahead (Posts.throat k)).1
  rintro ⟨l,k⟩ x hx
  obtain ⟨a,rfl,ha⟩ := A.in_patch M W hc l k
    (hx.trans (by linarith [R.positive] : 100*D ≤ 2000*D))
  exact A.side_near M l k (x := a) (by linarith [(M l).large,R.positive])

theorem recovered (hd : 1 ≤ D) :
    ∃ tag, (A.tests M).Passes W.source D tag ∧
      (∀ a, tag (.inr a) = A.peg a) ∧
      (∀ x, (∀ s, 10*D < gd W.source ((A.tests M).mark s) x) → tag x = A.table M x) ∧
      ∀ s x, (A.tests M).collar W.source D s x →
        tag x = (A.tests M).sides s ((A.tests M).sign W.source s x) := by
  obtain ⟨P⟩ := A.witness M W hc
  obtain ⟨tag,h₁,h₂,h₃⟩ := P.recover W.connected hd
  refine ⟨tag,h₁,?_,h₂,h₃⟩
  intro a
  apply h₂
  rintro ⟨l,k⟩
  exact lt_trans (by linarith [(M l).large]) (W.far hc l k a)

end Shades
end Diagram
end KiwiLean.R412.Routing
