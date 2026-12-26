import KiwiLean.R404.QuadTrim

/-! An arbitrary column profile is a top mask. Pointwise
minimum of profiles therefore describes the exact joint event. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

open RectangleCrossing

def roof (s : ℕ) (f : ℤ → ℤ) := {u : Site |
  (s:ℤ) ≤ u.1 ∧ u.1 ≤ 2*(s:ℤ) ∧ f u.1 < u.2}

theorem roof_mask (s : ℕ) (f : ℤ → ℤ) : TopMask s (roof s f) := by
  constructor
  · intro x hx
    change (s:ℝ) ≤ (x.1:ℝ) ∧ (x.1:ℝ) ≤ 2*(s:ℝ)
    exact_mod_cast And.intro hx.1 hx.2.1
  intro x hx
  have up (n : ℕ) : Walk (roof s f) x (x.1,x.2+n) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,add_zero] using Walk.refl hx
    | succ n ih =>
      refine ih.tail (Or.inr (Or.inl ⟨rfl,?_⟩)) ⟨hx.1,hx.2.1,?_⟩
      · simp
      change f x.1 < x.2 + ((n+1:ℕ):ℤ)
      exact hx.2.2.trans_le (le_add_of_nonneg_right (by positivity))
  exact ⟨_,show 3*(s:ℤ) < x.2 + (3*(s:ℤ)+1-x.2).toNat by omega,up _⟩

theorem roof_min {s : ℕ} (sp : 0 < s) (W : Set Site) (f g : ℤ → ℤ) :
    horizontal s (W \ roof s f) ∩ horizontal s (W \ roof s g) =
      horizontal s (W \ roof s (fun j => min (f j) (g j))) := by
  let A := fun b : Bool => roof s (if b then f else g)
  have pay := masked_joint sp (fun b => show TopMask s (A b) from roof_mask s _) W
  have eq : (⋃ b : Bool, A b) = roof s (fun j => min (f j) (g j)) := by
    ext x
    simp [A,roof,min_lt_iff]
    tauto
  rw [eq] at pay
  refine Eq.trans ?_ pay
  ext ω
  simp only [mem_iInter,mem_inter_iff,Bool.forall_bool,A,ite_true,Bool.false_eq_true,ite_false]
  tauto

#print axioms roof_min

end
end KiwiLean.R404.Triangular.QuadLimit
