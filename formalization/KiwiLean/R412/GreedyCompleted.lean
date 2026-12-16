import KiwiLean.R412.GreedyLane
import KiwiLean.R412.SchemeCompleted

/-!
# R412: the greedy orders realize the same polylogarithmic guarantee

The anchor argument proves a bounded variation order exists; the
program does not inspect that witness. It uses only the supplied
vertex lists, bin keys and distances in the augmented graph.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Perturbation Markers

variable {X J I E V Q : Type*} {B Z : Type} [Fintype X] [Fintype E]
  {R : Scheme X J I B Z E} {Y : Temporary X E} {a : ℕ}

theorem Tours.greedy_completed [DecidableEq X] [Fintype V] [Fintype B] {S : SimpleGraph V}
    (ho : R.Tours Y a) (A : Augmentation S R.graph) (hs : S.Connected)
    (hg : R.graph.Connected) (hc : ∀ x, ∃ j, gd R.graph (R.anchor j) x ≤ R.Δ*R.D)
    (C : E → Course X) (L : E → Lane X) (hL : ∀ e, (L e).Models (C e))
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
      (∀ e, (D e).order = (L e).greedy R.graph.dist) ∧
      let N := reinsert (layout R.graph D) f extra (Fintype.card V)
      Positive N ∧ Function.Injective (f ∘ A.inc) ∧
      ∀ x y, gd S x y ≤ distance N (f (A.inc x)) (f (A.inc y)) ∧
        (distance N (f (A.inc x)) (f (A.inc y)) : ℝ) ≤
          (2*Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28)) * gd S x y := by
  obtain ⟨C₀,hC,⟨H₀⟩⟩ := ho.install hg hc C hm hp b t loc hn
  have hm₀ (e : E) : (L e).Models (C₀ e) :=
    ⟨(hL e).count.trans (hC e).count.symm,fun i =>
      ((hC e).groups i).symm.trans ((hL e).group i)⟩
  obtain ⟨D,h₁,h₂,⟨H⟩⟩ := greedy_routes hg H₀ hm₀
  have hD (e : E) : (C e).Reordered (D e) :=
    ⟨(h₁ e).count.trans (hC e).count,(h₁ e).position.trans (hC e).position,fun i =>
      ((hC e).groups i).trans ((h₁ e).groups i)⟩
  have hcard := Fintype.card_le_of_injective A.inc A.left.injective
  have hj' (x y : V) (hxy : S.Adj x y) : ∃ m ≤ R.b, Across D R.U (A.inc x) (A.inc y) m := by
    obtain ⟨m,hm,hp⟩ := hj _ _ hxy
    exact ⟨m,hm,hp.reorder hD⟩
  obtain ⟨hpos,hinj,hl⟩ := completed_layout A hs hg H (U_pos (hV.trans hcard) hb hd)
    (by positivity) (mul_nonneg (by norm_num) (R.binBudget_nonneg a)) R.b hj' hr extra
  refine ⟨D,hD,h₂,hpos,hinj,fun x y => ⟨(hl x y).1,(hl x y).2.trans ?_⟩⟩
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hc' := R.routeBudget_source hV hcard hu hb' hd' he ht hx hW ha
  have hq : (0:ℝ) ≤ R.b * ((R.Δ:ℝ)*R.D) := by positivity
  unfold routeBudget at hc'
  linarith

#print axioms Tours.greedy_completed
end KiwiLean.R412.Routing.Scheme
