import KiwiLean.R412.SchemeOrders
import KiwiLean.R412.PolylogSource
import KiwiLean.R412.Reinsertion

/-!
# R412: completed lengths and distortion after bin-order installation

The temporary courses need no variation bound, only geometric tests.
Reinsert arbitrary additional arcs of length equal to the original source
cardinality. Topological compatibility with the prescribed target, and
the existence of the initial courses, are separate requirements.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Perturbation Markers

variable {X J I E V Q : Type*} {B Z : Type} [Fintype X] [Fintype E]
  {R : Scheme X J I B Z E} {Y : Temporary X E} {a : ℕ}

omit [Fintype E] in
lemma U_pos (hn : 2 ≤ Fintype.card X) (hb : 1 ≤ R.b) (hd : 1 ≤ R.Δ) : 0 < R.U := by
  have hh : 0 < partitionCount R.b (Fintype.card X) := by
    have hl := Polylog.level_one hn
    unfold partitionCount
    positivity
  have hm : 0 < R.M := hh
  unfold U amp amplification T₀
  positivity

theorem Tours.completed [Fintype V] [Fintype B] {S : SimpleGraph V}
    (ho : R.Tours Y a) (A : Augmentation S R.graph) (hs : S.Connected)
    (hg : R.graph.Connected) (hc : ∀ x, ∃ j, gd R.graph (R.anchor j) x ≤ R.Δ*R.D)
    (C : E → Course X)
    (hm : ∀ e x, x ∈ (C e).order → Y.onEdge e x)
    (hp : ∀ e x, x ∈ (C e).order → (C e).pos x = Y.pos e x)
    (b : ∀ e, (C e).Binned R.U) (t : ∀ e, (C e).Traversal R.U)
    (loc : ∀ e, (C e).Local R.graph R.U ((R.Δ:ℝ)*R.D)) (hn : ∀ e, (C e).order.Nodup)
    (hj : ∀ x y, S.Adj x y → ∃ m ≤ R.b, Across C R.U (A.inc x) (A.inc y) m)
    {f : X → Q} {back : Q → X} (hr : Function.LeftInverse back f) (extra : Q → Q → Prop)
    {h p : ℕ} (hV : 2 ≤ Fintype.card V) (hu : Fintype.card X ≤ Fintype.card V + h)
    (hb : 1 ≤ R.b) (hb' : R.b ≤ h) (hd : 1 ≤ R.Δ) (hd' : R.Δ ≤ h)
    (he : Fintype.card E ≤ h) (ht : Fintype.card B ≤ h)
    (hx : R.auxiliary.card ≤ h) (hW : R.W ≤ h * levels (Fintype.card X)^p)
    (ha : a ≤ Fintype.card B * Fintype.card E * (Fintype.card E+1)^2 *
      (levels (Fintype.card X)+1)) :
    ∃ D : E → Course X, (∀ e, (C e).Reordered (D e)) ∧
      let N := reinsert (layout R.graph D) f extra (Fintype.card V)
      Positive N ∧ Function.Injective (f ∘ A.inc) ∧
      ∀ x y, gd S x y ≤ distance N (f (A.inc x)) (f (A.inc y)) ∧
        (distance N (f (A.inc x)) (f (A.inc y)) : ℝ) ≤
          Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28) * gd S x y := by
  obtain ⟨D,hD,⟨H⟩⟩ := ho.install hg hc C hm hp b t loc hn
  have hcard := Fintype.card_le_of_injective A.inc A.left.injective
  have hj' (x y : V) (hxy : S.Adj x y) : ∃ m ≤ R.b, Across D R.U (A.inc x) (A.inc y) m := by
    obtain ⟨m,hm,hp⟩ := hj _ _ hxy
    exact ⟨m,hm,hp.reorder hD⟩
  obtain ⟨hpos,hinj,hl⟩ := completed_layout A hs hg H (U_pos (hV.trans hcard) hb hd)
    (by positivity) (R.binBudget_nonneg a) R.b hj' hr extra
  refine ⟨D,hD,hpos,hinj,fun x y => ⟨(hl x y).1,(hl x y).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right
    (R.routeBudget_source hV hcard hu hb' hd' he ht hx hW ha) (Nat.cast_nonneg _)

#print axioms Tours.completed
end KiwiLean.R412.Routing.Scheme
