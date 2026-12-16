import KiwiLean.R412.SideCharges

/-!
# R412 §6 (9): unclipped gap, with separate noise copies

The only comparison between actual scores on the test edge is a
one-sided bound on their difference. On the competing sides we use
individual noise budgets and suppression at the opposite point; we
never cancel distinct copies of a perturbation.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412

theorem amplification_budget {k L : ℝ} (hk : 1 ≤ k) (hL : 0 ≤ L) :
    2*(2*k+1)*L ≤ 1000*k^2*L := by
  exact mul_le_mul_of_nonneg_right (by nlinarith) hL

namespace SplitTree

variable {V E J : Type*} (T : SplitTree V E)

structure Gap (e : E) (x y : E → ℝ) (A L s P Q δ : ℝ) : Prop where
  ds : 0 ≤ s
  near : 0 ≤ P
  far : 0 ≤ Q
  nonneg : 0 ≤ δ
  witness : δ ≤ max (max P Q) s
  common : A*s-L*δ ≤ y e - x e
  left : T.carries e false x (L*δ) (A*P)
  right : T.carries e true y (L*δ) (A*Q)
  left_zero : T.suppressed e false y
  right_zero : T.suppressed e true x

variable [Fintype E]

/-- Difference of attained side maxima before clipping. -/
def raw (leaf : J → V) (x : E → ℝ) (e : E) (w : ℝ) : Prop :=
  ∃ X Y, T.sideMax leaf x e false (T.u e) X ∧
    T.sideMax leaf x e true (T.v e) Y ∧ w = x e + Y - X

/-- Some winning pair realizes this point. -/
def point (o : V) (leaf : J → V) (x : E → ℝ) (p : V → ℝ) : Prop :=
  ∃ a b s, Balanced T.metric leaf (T.radii o leaf x) a b s p

variable {o : V} {leaf : J → V} {e : E} {x y : E → ℝ} {p : V → ℝ}
  {A L s P Q δ k w w' : ℝ}

theorem raw_exists [Fintype J] (hl : T.spans leaf) (x : E → ℝ) (e : E) :
    ∃ w, T.raw leaf x e w := by
  obtain ⟨X,hX⟩ := T.sideMax_exists leaf x e false (T.u e) (hl _ _)
  obtain ⟨Y,hY⟩ := T.sideMax_exists leaf x e true (T.v e) (hl _ _)
  exact ⟨_,X,Y,hX,hY,rfl⟩

theorem project_raw (ho : ∀ f, T.side f o = false) (hp : T.point o leaf x p)
    (hw : T.raw leaf x e w) : T.project e p = clip (T.cost e) w := by
  obtain ⟨_,_,_,hp⟩ := hp
  obtain ⟨_,_,hX,hY,rfl⟩ := hw
  exact T.projection ho hp hX hY

theorem gap_charge (hl : T.spans leaf) (hk : (Fintype.card E:ℝ) ≤ k) (hL : 0 ≤ L)
    (h : T.Gap e x y A L s P Q δ) (hw : T.raw leaf x e w) (hw' : T.raw leaf y e w') :
    A*(s+P+Q)-(2*k+1)*L*δ ≤ w'-w := by
  obtain ⟨X,U,hX,hU,rfl⟩ := hw
  obtain ⟨V,Y,hV,hY,rfl⟩ := hw'
  have hM := mul_nonneg hL h.nonneg
  have hx := T.side_lower hl hk hM h.left hX
  have hy := T.side_lower hl hk hM h.right hY
  rw [T.side_zero h.left_zero hV,T.side_zero h.right_zero hU]
  linarith [h.common]

/-- Equation (9), including both side contributions. -/
theorem raw_gap (hl : T.spans leaf) (hk : (Fintype.card E:ℝ) ≤ k) (hL : 0 ≤ L)
    (hA : 2*(2*k+1)*L ≤ A)
    (h : T.Gap e x y A L s P Q δ) (hw : T.raw leaf x e w) (hw' : T.raw leaf y e w') :
    (A/2)*(s+P+Q) ≤ w'-w := by
  have hk' : 0 ≤ k := le_trans (Nat.cast_nonneg _) hk
  have ha : 0 ≤ A := le_trans (by positivity) hA
  have hd : δ ≤ s+P+Q := h.witness.trans (max_le
    (max_le (by linarith [h.ds,h.far]) (by linarith [h.ds,h.near])) (by linarith [h.near,h.far]))
  linarith [T.gap_charge hl hk hL h hw hw',mul_le_mul_of_nonneg_right hA h.nonneg,
    mul_le_mul_of_nonneg_left hd ha]

/-- A raw comparison needing just the common-edge part s. -/
def compares (e : E) (x y : E → ℝ) (A L s : ℝ) : Prop :=
  ∃ P Q δ, T.Gap e x y A L s P Q δ

theorem raw_rise (hl : T.spans leaf) (hk : (Fintype.card E:ℝ) ≤ k) (hL : 0 ≤ L)
    (hA : 2*(2*k+1)*L ≤ A)
    (h : T.compares e x y A L s) (hw : T.raw leaf x e w) (hw' : T.raw leaf y e w') :
    (A/2)*s ≤ w'-w := by
  obtain ⟨P,Q,δ,h⟩ := h
  have hk' : 0 ≤ k := le_trans (Nat.cast_nonneg _) hk
  have ha : 0 ≤ A := le_trans (by positivity) hA
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith [h.near,h.far]) (by positivity))
    (T.raw_gap hl hk hL hA h hw hw')

end SplitTree
end KiwiLean.R412
