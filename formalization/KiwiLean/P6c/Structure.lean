import KiwiLean.P6c.StructureCore
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Explicit constants and the eventual affine structural theorem,
conditional only on the construction's extension-count lower bound. -/
namespace KiwiLean.P6c.Structure
open Finset
noncomputable section

def unitWidth (r : ℕ) := (2*r+1)*(2*r+2) + 4*(2*r+1)^2 + 7

theorem width_bound {s K : ℕ} (r : ℕ) (hK : 0 < K) (hs : K ≤ s) :
    width r s K + 6*K*K + s^2 ≤ unitWidth r * s^2 := by
  have hp : 0 < s := hK.trans_le hs
  have hsq : s ≤ s^2 := by nlinarith
  have h₁ : r*(s^2+1)+2*K ≤ r*(2*s^2)+2*s^2 :=
    add_le_add (Nat.mul_le_mul_left r (by omega)) (Nat.mul_le_mul_left 2 (hs.trans hsq))
  have h₂ : (2*r+1)*(s+1) ≤ (2*r+1)*(2*s) := Nat.mul_le_mul_left _ (by omega)
  unfold width
  calc
    _ ≤ (2*r+1)*(r*(2*s^2)+2*s^2) + 2*((2*r+1)*s)*((2*r+1)*(2*s))
        + 6*s*s + s^2 :=
      add_le_add (add_le_add (add_le_add (Nat.mul_le_mul_left _ h₁)
        (Nat.mul_le_mul_left _ h₂)) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hs)) le_rfl
    _ = _ := by unfold unitWidth; ring

/-- An arithmetic choice of scale avoiding logarithms and all analytic limits. -/
theorem square_scale {n B K : ℕ} (hB : 0 < B) (hn : B*K^2 ≤ n) :
    ∃ s : ℕ, K ≤ s ∧ B*s^2 ≤ n ∧ n ≤ 2*B*(s^2+1) := by
  let s := Nat.sqrt (n/B)
  have hlo : s^2*B ≤ n := (Nat.le_div_iff_mul_le hB).mp (Nat.sqrt_le' (n/B))
  have hhi : n < (s+1)^2*B := (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_sqrt' (n/B))
  have hmid : ∀ t : ℕ, (t+1)^2 ≤ 2*(t^2+1) := by
    intro t
    cases t with
    | zero => decide
    | succ t => nlinarith
  refine ⟨s,Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hB).mpr ?_),?_,?_⟩
  · rwa [mul_comm]
  · rwa [mul_comm]
  · calc
      n ≤ (s+1)^2*B := hhi.le
      _ ≤ (2*(s^2+1))*B := Nat.mul_le_mul_right _ (hmid s)
      _ = _ := by ring

/-- n ≥ B K² suffices, with B and K independent of the poset. -/
theorem extract_linear {V : Type} [PartialOrder V] [DecidableEq V] [Fintype V]
    (r F L B K : ℕ) (hr : 0 < r) (hL : 0 < L)
    (hB : B = L*unitWidth r) (hK : K = F*(2*B)^r + 1)
    (hn : B*K^2 ≤ Fintype.card V)
    (hslack : L*((r-1)*Fintype.card V) + Fintype.card V ≤ L*comparisonCount V)
    (hA : (Fintype.card V).factorial ≤ F*(Fintype.card V)^r * KiwiLean.P6a.extensions V) :
    ∃ (q : ℕ) (C : Finset V), 0 < q ∧ Fintype.card V ≤ 4*B*q ∧ Core r q K C := by
  have hb : 0 < B := by rw [hB]; unfold unitWidth; positivity
  have hk : 0 < K := by omega
  obtain ⟨s,hs,hlo,hhi⟩ := square_scale hb hn
  have hs' : 0 < s := hk.trans_le hs
  have hsq : 0 < s^2 := by positivity
  have hcost : F*(Fintype.card V)^r ≤ K*(s^2+1)^r := by
    calc
      _ ≤ F*(2*B*(s^2+1))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi _)
      _ = F*(2*B)^r*(s^2+1)^r := by rw [mul_pow,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hm : (r-1)*Fintype.card V + width r s K + 6*K*K + s^2 ≤ comparisonCount V := by
    apply le_of_mul_le_mul_left _ hL
    have hw := width_bound r hk hs
    calc
      _ ≤ L*((r-1)*Fintype.card V + unitWidth r*s^2) := Nat.mul_le_mul_left L (by omega)
      _ = L*((r-1)*Fintype.card V) + B*s^2 := by rw [mul_add,← mul_assoc L (unitWidth r),← hB]
      _ ≤ _ := (add_le_add le_rfl hlo).trans hslack
  obtain ⟨C,hC⟩ := extract r s K hr hk hs (hA.trans (Nat.mul_le_mul_right _ hcost)) hm
  refine ⟨s^2,C,hsq,hhi.trans ?_,hC⟩
  calc
    _ ≤ 2*B*(2*s^2) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- For m = a n + b with a > r-1, all sufficiently large admissible
orders with extension fraction at least 1/(F n^r) admit the same uniform
structural bounds. B, K and n₀ do not depend on the ground type or order. -/
theorem affine_structure (r F : ℕ) (a b : ℚ) (hr : 0 < r) (ha : (r : ℚ)-1 < a) :
    ∃ B K n₀ : ℕ, 0 < B ∧ 0 < K ∧
      ∀ (V : Type) [PartialOrder V] [DecidableEq V] [Fintype V],
        n₀ ≤ Fintype.card V →
        (comparisonCount V : ℚ) = a * Fintype.card V + b →
        (Fintype.card V).factorial ≤ F*(Fintype.card V)^r * KiwiLean.P6a.extensions V →
        ∃ (q : ℕ) (C : Finset V), 0 < q ∧ Fintype.card V ≤ 4*B*q ∧ Core r q K C := by
  have ha' : 0 < a - ((r-1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hr,Nat.cast_one]
    exact sub_pos.mpr ha
  obtain ⟨L,hL⟩ := exists_nat_gt (2 / (a - ((r-1 : ℕ) : ℚ)))
  have hLp : 0 < L := by
    have hh : (0 : ℚ) < L := lt_trans (div_pos (by norm_num) ha') hL
    exact_mod_cast hh
  have hslope := (div_lt_iff₀ ha').mp hL
  obtain ⟨M,hM⟩ := exists_nat_ge (-(L : ℚ)*b)
  let B := L * unitWidth r
  let K := F*(2*B)^r+1
  refine ⟨B,K,max M (B*K^2),by unfold B unitWidth; positivity,
    by unfold K; positivity,?_⟩
  intro V _ _ _ hn hm hA
  have hmin := max_le_iff.mp hn
  apply extract_linear r F L B K hr hLp rfl rfl hmin.2 _ hA
  have hth : -(L : ℚ)*b ≤ Fintype.card V := hM.trans (by exact_mod_cast hmin.1)
  have hs := mul_le_mul_of_nonneg_right hslope.le
    (Nat.cast_nonneg (α := ℚ) (Fintype.card V))
  have he : (L : ℚ)*(((r-1 : ℕ) : ℚ)*Fintype.card V) + Fintype.card V ≤
      (L : ℚ)*comparisonCount V := by
    rw [hm]
    linarith
  exact_mod_cast he

#print axioms extract_linear
#print axioms affine_structure

end
end KiwiLean.P6c.Structure
