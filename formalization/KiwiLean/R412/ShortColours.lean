import KiwiLean.R412.ColourChange
import KiwiLean.R412.AugmentedInverse

/-!
# R412: the exact colours of every auxiliary leaf

The owner below an old vertex or a stub tip belongs to the old
short component. An owner chosen at a subdivision sample has its
exact position between the two adjacent seams. In either case
the new pendant graph edge imposes no extra seam crossing.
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

theorem flat [Fintype E] (hc : H.Whole) {u : V} (hx : Spread.Touches H O p F S u x) :
    A.raw M x = .inl (A.paint u) := by
  have he : ∃ t, dist (F.send x) t ≤ 1 ∧ A.point M t = .inl (A.paint u) := by
    rcases hx with hx|⟨a,ha,hu,s,hs,hx⟩
    · exact ⟨_,hx,A.at_vertex M hc u⟩
    refine ⟨_,hx,?_⟩
    rw [A.at_pos M hs,A.short M ha]
    rcases hu with rfl|rfl
    · rfl
    rw [A.tie _ ha]
  obtain ⟨t,ht,ht'⟩ := he
  rw [← A.at_sample,← ht']
  by_contra hn
  obtain ⟨l,k,hh,_⟩ := A.change M ht hn
  have hl := (R.inverse _ _).trans (mul_le_mul_of_nonneg_left hh R.positive.le)
  linarith [(M l).avoid hc l.property (Posts.throat k) hx,(M l).large,R.positive]

def peg (a : H.Pegs O.length S) : Tripling.Cluster C (Long S) :=
  Sum.elim (fun v => .inl (A.paint (H.home (H.deleted O.length S) v))) Sum.inr a

def table : X ⊕ H.Pegs O.length S → Tripling.Cluster C (Long S) :=
  Sum.elim (A.raw M) A.peg

def tests : Measurements (X ⊕ H.Pegs O.length S)
    (Tripling.Seam (Long S)) (Tripling.Cluster C (Long S)) :=
  Tripling.tests A.links
    (fun s => .inl ((M s.1).mark (Posts.throat s.2)))
    (fun s => .inl ((M s.1).probe (Posts.throat s.2)))

variable {h i : ℕ} {T : Host Z E}
  {z : V ⊕ ↥(H.deleted O.length S) → Z}
  {B : H.Bent O S h T (fun x => z (.inl x))}
  (W : Posts.Owners M B)

theorem owner_eq [Fintype E] (hc : H.Whole) (a : H.Pegs O.length S) :
    A.raw M (Hair.owners W.wire a) = A.peg a := by
  rcases a with a|⟨l,b⟩
  · exact A.flat M hc (W.visit a)
  rw [Hair.owners,W.joint,raw,(M l).onEdge]
  exact A.at_cut M l b

theorem crossing [Fintype E] (hc : H.Whole) (x y : X ⊕ H.Pegs O.length S)
    (hxy : W.source.Adj x y) (hne : A.table M x ≠ A.table M y) :
    ∃ k, (A.tests M).collar W.source D k x ∧ (A.tests M).collar W.source D k y := by
  rcases x with x|a <;> rcases y with y|b
  · change A.raw M x ≠ A.raw M y at hne
    rw [← A.at_sample,← A.at_sample] at hne
    obtain ⟨l,k,hu,hv⟩ := A.change M (F.edge hxy) hne
    let m := (M l).mark (Posts.throat k)
    refine ⟨(l,k),?_,?_⟩
    · change gd W.source (.inl m) (.inl x) ≤ 100*D
      rw [gd,W.old_dist]
      exact (R.inverse _ _).trans (mul_le_mul_of_nonneg_left
        (hu.trans (by norm_num : (2:ℝ) ≤ 100)) R.positive.le |>.trans_eq (mul_comm ..))
    change gd W.source (.inl m) (.inl y) ≤ 100*D
    rw [gd,W.old_dist]
    exact (R.inverse _ _).trans (mul_le_mul_of_nonneg_left
      (hv.trans (by norm_num : (3:ℝ) ≤ 100)) R.positive.le |>.trans_eq (mul_comm ..))
  · change x = Hair.owners W.wire b at hxy
    subst x
    exact (hne (A.owner_eq M W hc b)).elim
  · change y = Hair.owners W.wire a at hxy
    subst y
    exact (hne (A.owner_eq M W hc a).symm).elim
  exact (show False from hxy).elim

end Shades
end Diagram
end KiwiLean.R412.Routing
