import KiwiLean.R412.BudgetSystem

/-!
# R412: the simultaneous rational base system

The levels, centers and potential labels are finite rectangular
blocks. The earlier-level test deletes inactive pairs. All row
types here have polynomial cardinality even before deletion.
The box includes later columns, so the resulting LP stays bounded
after adding the directional constraints.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive
open Threshold

abbrev GaugeSlots (X I : Type*) (N m : ℕ) :=
  Fin (N+1) → Option (Fin (N+1) × X) → I → Fin m

namespace Tests

abbrev LevelRows (I X : Type*) :=
  MetricIndex X ⊕ (X × X) ⊕ X ⊕ GaugeRows I X

abbrev EarlierRows (I X : Type*) :=
  MetricIndex X ⊕ (X × X) ⊕ GaugeRows I X

abbrev Blocks (I X : Type*) (N m : ℕ) :=
  (Fin m ⊕ Fin m) ⊕ (Fin (N+1) × LevelRows I X) ⊕
    ((Fin (N+1) × Fin (N+1) × X) × EarlierRows I X)

variable {ι X I : Type*} {m L N : ℕ} (G : SimpleGraph X) (A : Family I X)
  (z : I → X) (d : Coordinates X m) (u : GaugeSlots X I N m) (s : ℕ → ℚ) (K : ℚ)

def protect (p : Prop) [Decidable p] (V : Tests ι m) : Tests ι m := fun a => guard p (V a)

theorem holds_protect (p : Prop) [Decidable p] (V : Tests ι m) (w : Fin m → ℝ) :
    (protect p V).Holds w ↔ (p → V.Holds w) := by
  simp only [Holds,protect,valid_guard]
  exact ⟨fun h hp i => h i hp,fun h i hp => h hp i⟩

def current (L : ℕ) (j : Fin (N+1)) : Tests (LevelRows I X) m :=
  merge (metric (d.base j)) (merge (edges G (d.base j) (s j))
    (merge (measures A (d.base j) z L (10*K*s j))
      (diam A (d.base j) (u j none) L (4*K*s 0/s j))))

def earlier (L : ℕ) (p : Fin (N+1) × Fin (N+1) × X) : Tests (EarlierRows I X) m :=
  let f := d.extra p.1 p.2.1 p.2.2
  protect (p.2.1 < p.1)
    (merge (metric f) (merge (dominates (d.base p.1) f)
      (diam A f (u p.1 (some p.2)) L (4*K*s p.2.1/s p.1))))

def blocks (L : ℕ) : Tests (Blocks I X N m) m :=
  merge (box m) (merge (each (current G A z d u s K L)) (each (earlier A d u s K L)))

variable {A} (h : Uniform A L) (w : Fin m → ℝ)
include h

theorem holds_current (j : Fin (N+1)) :
    (current G A z d u s K L j).Holds w ↔
      (MetricRows (d.σ w j) ∧ ∀ x y, d.σ w j x y ≤ 1) ∧
      (∀ x y, G.Adj x y → d.σ w j x y ≤ 1/(s j:ℝ)) ∧
      (∀ x, ∑ i ∈ A.labels, A.mass i * (1-d.σ w j x (z i)) ≤ 10*(K:ℝ)*s j) ∧
      Gauge A (d.σ w j) (fun i => w (u j none i)) (4*(K:ℝ)*s 0/s j) := by
  rw [current,holds_merge,holds_metric,holds_merge,holds_edges,holds_merge,
    holds_measures h,holds_diam h]
  simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Coordinates.σ]
  rfl

theorem holds_earlier (j i : Fin (N+1)) (c : X) :
    (earlier A d u s K L (j,i,c)).Holds w ↔ (i < j →
      (MetricRows (d.χ w j i c) ∧ ∀ x y, d.χ w j i c x y ≤ 1) ∧
      (∀ x y, d.χ w j i c x y ≤ d.σ w j x y) ∧
      Gauge A (d.χ w j i c) (fun a => w (u j (some (i,c)) a)) (4*(K:ℝ)*s i/s j)) := by
  simp only [earlier,holds_protect,holds_merge,holds_metric,holds_dominates,
    holds_diam h,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Coordinates.χ,Coordinates.σ]
  rfl

theorem sound (H : (blocks G A z d u s K L).Holds w) :
    d.BaseRows w G A z N (fun j => (s j:ℝ)) K := by
  rw [blocks,holds_merge,holds_merge,holds_each,holds_each] at H
  have B (j : ℕ) (hj : j ≤ N) := (holds_current G z d u s K h w
    ⟨j,Nat.lt_succ_of_le hj⟩).mp (H.2.1 _)
  have D (j : ℕ) (hj : j ≤ N) (i : ℕ) (hi : i < j) (c : X) :=
    (holds_earlier d u s K h w ⟨j,Nat.lt_succ_of_le hj⟩
      ⟨i,Nat.lt_succ_of_le (hi.le.trans hj)⟩ c).mp (H.2.2 _) hi
  exact ⟨fun j hj => (B j hj).1.1,fun j hj i hi c => (D j hj i hi c).1.1,
    fun j hj => (B j hj).2.1,fun j hj => (B j hj).1.2,
    fun j hj i hi c => (D j hj i hi c).2.1,fun j hj => (B j hj).2.2.2.rows,
    fun j hj i hi c => (D j hj i hi c).2.2.rows,fun j hj => (B j hj).2.2.1⟩

omit h in
theorem boxed : (blocks G A z d u s K L).matrix.box := by
  intro x hx a
  rw [← rat_matrix,blocks,holds_merge,holds_box] at hx
  exact_mod_cast hx.1 a

end Tests
end KiwiLean.R412.Adaptive
