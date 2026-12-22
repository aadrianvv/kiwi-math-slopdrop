import KiwiLean.S0001.CutDirichlet
import Mathlib.Tactic.FieldSimp

/-! Translate between the usual nonnegative off-diagonal jump rates and the
normalized stationary-mass weighted formulation. The diagonal rate is taken
as zero, since self-transitions do not appear in hitting-time equations. -/

open scoped BigOperators
open Finset
noncomputable section
namespace KiwiLean.S0001.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

def jumpFlow (w : V → ℝ) (q : V → V → ℝ) (x z : V) : ℝ :=
  w x * q x z

def rateStationary (w : V → ℝ) (q : V → V → ℝ) : Prop :=
  ∀ x, w x * (∑ z, q x z) = ∑ z, w z * q z x

def rateDirichlet (q : V → V → ℝ) (h : V → ℝ) (y : V) : Prop :=
  h y = 0 ∧ ∀ x ≠ y, (∑ z, q x z * (h x - h z)) = 1

def revRate (w : V → ℝ) (q : V → V → ℝ) (x z : V) : ℝ :=
  (w x * q x z + w z * q z x) / (2 * w x)

omit [DecidableEq V] in
lemma jumpFlow_balanced (w : V → ℝ) (q : V → V → ℝ)
    (hstat : rateStationary w q) : balanced (jumpFlow w q) := by
  intro x
  unfold jumpFlow
  rw [← Finset.mul_sum]
  exact hstat x

omit [DecidableEq V] in
lemma jumpFlow_dirichlet (w : V → ℝ) (q : V → V → ℝ) (h : V → ℝ)
    (y : V) (hd : rateDirichlet q h y) : dirichlet (jumpFlow w q) w h y := by
  refine ⟨hd.1, ?_⟩
  intro x hx
  unfold jumpFlow
  simp_rw [mul_assoc, ← Finset.mul_sum, hd.2 x hx, mul_one]

omit [Fintype V] [DecidableEq V] in
lemma revRate_flow (w : V → ℝ) (q : V → V → ℝ) (hw : ∀ x, 0 < w x) :
    jumpFlow w (revRate w q) = symmetricPart (jumpFlow w q) := by
  funext x z
  unfold jumpFlow revRate symmetricPart
  have hn := ne_of_gt (hw x)
  field_simp [hn]

omit [DecidableEq V] in
lemma dirichlet_nonnegative (a : V → V → ℝ) (w h : V → ℝ) (y : V)
    (hw : ∀ x, 0 < w x) (ha : ∀ x z, 0 ≤ a x z)
    (hd : dirichlet a w h y) : ∀ x, 0 ≤ h x := by
  intro x
  by_contra! hneg
  obtain ⟨v, _, hmin⟩ := Finset.exists_min_image (univ : Finset V) h ⟨x, mem_univ x⟩
  have hnv : h v < 0 := lt_of_le_of_lt (hmin x (mem_univ x)) hneg
  have hv : v ≠ y := by
    intro e
    rw [e, hd.1] at hnv
    exact (lt_irrefl 0) hnv
  have he : (∑ z, a v z * (h v - h z)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro z _
    exact mul_nonpos_of_nonneg_of_nonpos (ha v z) (sub_nonpos.mpr (hmin z (mem_univ z)))
  rw [hd.2 v hv] at he
  exact (not_le_of_gt (hw v)) he

/-- Finite rate-matrix hitting comparison. The only probabilistic input is
    the usual Poisson equations for the original and the reversed chains;
    in particular the sign of their hitting solutions follows from the
    equations, not an extra hypothesis. -/
theorem reversibilized_rate_hitting_bound (w : V → ℝ) (q : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (hq : ∀ x z, 0 ≤ q x z) (hstat : rateStationary w q)
    (h hs : V → V → ℝ) (H : ℝ) (hHpos : 0 < H)
    (hH : ∀ y x, h y x ≤ H)
    (hd : ∀ y, rateDirichlet q (h y) y)
    (hsd : ∀ y, rateDirichlet (revRate w q) (hs y) y) :
    ∀ y x, hs y x ≤ 2 * H * ((Fintype.card V : ℝ) - 1) := by
  have ha : ∀ x z, 0 ≤ jumpFlow w q x z := by
    intro x z
    exact mul_nonneg (hw x).le (hq x z)
  have hc : ∀ x z, 0 ≤ symmetricPart (jumpFlow w q) x z := by
    intro x z
    unfold symmetricPart
    exact div_nonneg (add_nonneg (ha x z) (ha z x)) (by norm_num)
  have hD : ∀ y, dirichlet (jumpFlow w q) w (h y) y :=
    fun y ↦ jumpFlow_dirichlet w q (h y) y (hd y)
  have hsD : ∀ y, dirichlet (symmetricPart (jumpFlow w q)) w (hs y) y := by
    intro y
    rw [← revRate_flow w q hw]
    exact jumpFlow_dirichlet w (revRate w q) (hs y) y (hsd y)
  exact symm_dirichlet_hitting_bound (jumpFlow w q) w (fun x ↦ (hw x).le) hsum ha
    (jumpFlow_balanced w q hstat) H hHpos h hs
    (fun y ↦ dirichlet_nonnegative _ _ _ _ hw ha (hD y)) hH hD
    (fun y ↦ dirichlet_nonnegative _ _ _ _ hw hc (hsD y)) hsD

end KiwiLean.S0001.Cut

#print axioms KiwiLean.S0001.Cut.symm_dirichlet_hitting_bound
#print axioms KiwiLean.S0001.Cut.reversibilized_rate_hitting_bound
