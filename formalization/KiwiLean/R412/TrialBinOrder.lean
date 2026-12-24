import KiwiLean.R412.WindowBudget
import KiwiLean.R412.ObservedTickets

/-!
# R412: the actual tour of a bin of an accepted trial

The hypotheses concern a tested family on the temporary host: avoidance
of overload, coverage by eligible assignments, and the geometric jump
of a nonwrapping label. The tree selection, tickets, exceptional payment
and boundary-rooted forest tour are deductions, not further inputs.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Trial
open Bump Tuples

variable {X J I E A Ω : Type*} {B Z : Type}
  [Fintype X] [DecidableEq X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype Z] [DecidableEq Z] [Fintype A]
  {R : Scheme X J I B Z E} (T : R.Trial) (H : R.LocalTests)

theorem bin_order
    (ht : TreeList R.graph R.trees R.W) (Y : Temporary X E)
    {ρ : A → Ω → X → X → Prop} {σ : Ω}
    (edge : A → E) (r : A → ℝ) (hr : ∀ a, 1 ≤ r a)
    (hσ : ¬overload (fun a => observed R.sheet.labels labelVertex T.D (r a)) ρ
      (3*R.threshold (Fintype.card A)) σ)
    (active : A → X → Prop) (ha : ∀ a x, active a x → Y.onEdge (edge a) x)
    (hR : ∀ a x y, active a x → active a y →
      ⌊Y.pos (edge a) x/r a⌋ = ⌊Y.pos (edge a) y/r a⌋ → ρ a σ x y)
    (hc : ∀ i ∈ R.sheet.labels.labels, ∃ a,
      i ∈ band R.sheet.labels T.D (r a) ∧ active a (labelVertex i))
    (hj : ∀ i ∈ R.sheet.labels.labels, ¬ (T.profileChart H).wraps T.C i →
      ∀ y ∈ R.sheet.labels.points i, ∃ c, Y.Trip (labelVertex i) y c ∧
        c ≤ R.L/2 * size T.D (R.sheet.labels.points i))
    {S : Finset X} (j : J) (hS : ∀ x ∈ S, 2 * R.graph.dist (R.anchor j) x ≤ R.radius)
    (f : E) (z : X) (hz : Y.onEdge f z)
    (hbin : ∀ y ∈ S, Y.onEdge f y ∧ |Y.pos f y - Y.pos f z| ≤ 4*R.U) :
    ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧
      variation R.graph l ≤ R.binBudget (Fintype.card A) := by
  let tk := bandTickets R.graph R.anchor R.trees R.radius T.D r
  have hm : mass tk = (fun a => observed R.sheet.labels labelVertex T.D (r a)) :=
    funext fun a => funext fun x => mass_bandTickets _ _ _ _ _ _ a x
  have hb : 0 ≤ 3 * R.threshold (Fintype.card A) :=
    mul_nonneg (by norm_num) (R.threshold_nonneg _)
  rw [← hm] at hσ
  have hanc : ∀ i y, y ∈ S → ∀ x, ancestor R.graph (R.trees i) (R.anchor j) R.radius y x →
      x ∈ T.wrapping H j i ∨ ∃ a, i ∈ tk a j x ∧ active a x ∧
        ∃ c, Y.Trip x y c ∧ c ≤ R.L * r a := by
    intro i y _ x hxy
    have hx : R.graph.dist (R.anchor j) x ≤ R.radius := by
      obtain ⟨p,_,_,hp⟩ := hxy
      exact hp x p.end_mem_support
    have hu : (j,i,x) ∈ R.sheet.labels.labels := mem_filter.mpr ⟨mem_univ _,hx⟩
    by_cases hw : (T.profileChart H).wraps T.C (j,i,x)
    · exact .inl (mem_filter.mpr ⟨mem_univ _,hx,hw⟩)
    obtain ⟨a,hs,ha'⟩ := hc _ hu
    obtain ⟨c,hc',hc''⟩ := hj _ hu hw y (mem_descendants.mpr hxy)
    refine .inr ⟨a,(mem_bandTickets _ _ _ _ _ _ _ _ _ _).mpr hs,ha',c,hc',hc''.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (mem_filter.mp hs).2.2.le
      (div_nonneg R.L_nonneg (by norm_num))).trans_eq (by ring)
  obtain ⟨l,hl,hS',hv⟩ := anchor_order Y tk (T.wrapping H) H.connected ht R.anchor j R.radius
    hS hb hσ edge r hr active ha hR f z hz hbin hanc R.U_nonneg R.windows_ge
  refine ⟨l,hl,hS',hv.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add (T.exceptions_bound H) le_rfl) (by norm_num)

#print axioms bin_order
end KiwiLean.R412.Routing.Scheme.Trial
