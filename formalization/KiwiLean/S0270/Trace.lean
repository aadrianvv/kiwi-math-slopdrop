module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0270

open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def killed (P : V → V → ℝ) (W : Finset V) (x y : V) : ℝ :=
  if x ∈ W ∨ y ∈ W then 0 else P x y

def avoid (P : V → V → ℝ) (W : Finset V) (n : ℕ) (x y : V) : ℝ :=
  ((Matrix.of (killed P W)) ^ n) x y

def hitOutside (P : V → V → ℝ) (W : Finset V) (x y : V) : ℝ :=
  ∑ z : V, ∑' n : ℕ, avoid P W n x z * P z y

def traceKernel (P : V → V → ℝ) (W : Finset V) (x y : V) : ℝ :=
  ∑ z : V, P x z * (if z ∈ W then (if z = y then 1 else 0) else hitOutside P W z y)

lemma avoid_zero (P : V → V → ℝ) (W : Finset V) (x y : V) :
    avoid P W 0 x y = if x = y then 1 else 0 := by
  simp [avoid, Matrix.one_apply]

lemma avoid_succ_end (P : V → V → ℝ) (W : Finset V) (n : ℕ) (x y : V) :
    avoid P W (n + 1) x y = ∑ z : V, avoid P W n x z * killed P W z y := by
  simp [avoid, pow_succ, Matrix.mul_apply]

lemma avoid_succ_start (P : V → V → ℝ) (W : Finset V) (n : ℕ) (x y : V) :
    avoid P W (n + 1) x y = ∑ z : V, killed P W x z * avoid P W n z y := by
  simp [avoid, pow_succ', Matrix.mul_apply]

omit [Fintype V] in
lemma weighted_killed {P : V → V → ℝ} {W : Finset V} {w : V → ℝ}
    (hw : ∀ x y, w x * P x y = w y * P y x) (x y : V) :
    w x * killed P W x y = w y * killed P W y x := by
  by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;>
    simp [killed, hx, hy, hw]

lemma weighted_avoid {P : V → V → ℝ} {W : Finset V} {w : V → ℝ}
    (hw : ∀ x y, w x * P x y = w y * P y x) (n : ℕ) (x y : V) :
    w x * avoid P W n x y = w y * avoid P W n y x := by
  induction n generalizing x y with
  | zero =>
      by_cases h : x = y
      · subst y
        simp [avoid_zero]
      · simp [avoid_zero, h, Ne.symm h]
  | succ n ih =>
      rw [avoid_succ_end, avoid_succ_start]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      have h₁ := ih x z
      have h₂ := weighted_killed (W := W) hw z y
      calc
        w x * (avoid P W n x z * killed P W z y)
            = (w x * avoid P W n x z) * killed P W z y := by ring
        _ = (w z * avoid P W n z x) * killed P W z y := by rw [h₁]
        _ = avoid P W n z x * (w z * killed P W z y) := by ring
        _ = avoid P W n z x * (w y * killed P W y z) := by rw [h₂]
        _ = w y * (killed P W y z * avoid P W n z x) := by ring

lemma traceKernel_eq_of_mem {P : V → V → ℝ} {W : Finset V} {x y : V}
    (hy : y ∈ W) :
    traceKernel P W x y = P x y +
      ∑ z ∈ Finset.univ.filter (fun z ↦ z ∉ W), P x z * hitOutside P W z y := by
  classical
  unfold traceKernel
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z ↦ z ∈ W)
    (fun z ↦ P x z * (if z ∈ W then (if z = y then 1 else 0) else hitOutside P W z y))]
  have hinside :
      (∑ z ∈ Finset.univ.filter (fun z ↦ z ∈ W),
        P x z * (if z ∈ W then (if z = y then 1 else 0) else hitOutside P W z y)) = P x y := by
    calc
      _ = P x y * (if y ∈ W then (if y = y then 1 else 0) else hitOutside P W y y) := by
        apply Finset.sum_eq_single y
        · intro b hb hby
          have hbW : b ∈ W := (Finset.mem_filter.mp hb).2
          simp [hbW, hby]
        · intro hy'
          exact (hy' (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)).elim
      _ = P x y := by simp [hy]
  rw [hinside]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  have hzW : z ∉ W := (Finset.mem_filter.mp hz).2
  simp [hzW]

def outside (W : Finset V) : Finset V :=
  Finset.univ.filter (fun z ↦ z ∉ W)

lemma mem_outside {W : Finset V} {z : V} : z ∈ outside W ↔ z ∉ W := by
  simp [outside]

lemma avoid_eq_zero_of_outside_left_of_mem_right {P : V → V → ℝ} {W : Finset V}
    {x y : V} (hx : x ∉ W) (hy : y ∈ W) (n : ℕ) : avoid P W n x y = 0 := by
  have hxy : x ≠ y := by
    intro h
    subst y
    exact hx hy
  cases n with
  | zero => simp [avoid_zero, hxy]
  | succ n =>
      rw [avoid_succ_end]
      apply Finset.sum_eq_zero
      intro z _
      simp [killed, hy]

lemma hitOutside_eq_outside {P : V → V → ℝ} {W : Finset V} {x y : V}
    (hx : x ∉ W) :
    hitOutside P W x y = ∑ z ∈ outside W, ∑' n : ℕ, avoid P W n x z * P z y := by
  classical
  unfold hitOutside
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  have hzW : z ∈ W := by
    by_contra h
    exact hz (mem_outside.mpr h)
  have hzero (n : ℕ) : avoid P W n x z * P z y = 0 := by
    rw [avoid_eq_zero_of_outside_left_of_mem_right hx hzW n]
    ring
  simp [hzero]

def excursion (P : V → V → ℝ) (W : Finset V) (x y : V) : ℝ :=
  ∑ z ∈ outside W, ∑ u ∈ outside W, ∑' n : ℕ,
    P x z * (avoid P W n z u * P u y)

lemma traceKernel_eq_excursion {P : V → V → ℝ} {W : Finset V} {x y : V}
    (hy : y ∈ W) :
    traceKernel P W x y = P x y + excursion P W x y := by
  classical
  rw [traceKernel_eq_of_mem hy]
  congr 1
  unfold excursion
  apply Finset.sum_congr rfl
  intro z hz
  have hzW : z ∉ W := mem_outside.mp hz
  rw [hitOutside_eq_outside hzW, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [← tsum_mul_left]

lemma weighted_excursion {P : V → V → ℝ} {W : Finset V} {w : V → ℝ}
    (hw : ∀ x y, w x * P x y = w y * P y x) (n : ℕ) (x y z u : V) :
    w x * (P x z * (avoid P W n z u * P u y)) =
      w y * (P y u * (avoid P W n u z * P z x)) := by
  have h₁ := hw x z
  have h₂ := weighted_avoid (W := W) hw n z u
  have h₃ := hw u y
  calc
    w x * (P x z * (avoid P W n z u * P u y))
        = (w x * P x z) * avoid P W n z u * P u y := by ring
    _ = (w z * P z x) * avoid P W n z u * P u y := by rw [h₁]
    _ = P z x * (w z * avoid P W n z u) * P u y := by ring
    _ = P z x * (w u * avoid P W n u z) * P u y := by rw [h₂]
    _ = avoid P W n u z * (w u * P u y) * P z x := by ring
    _ = avoid P W n u z * (w y * P y u) * P z x := by rw [h₃]
    _ = w y * (P y u * (avoid P W n u z * P z x)) := by ring

lemma weighted_excursion_sum {P : V → V → ℝ} {W : Finset V} {w : V → ℝ}
    (hw : ∀ x y, w x * P x y = w y * P y x) (x y : V) :
    w x * excursion P W x y = w y * excursion P W y x := by
  classical
  unfold excursion
  simp_rw [Finset.mul_sum, ← tsum_mul_left]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro z _
  apply tsum_congr
  intro n
  exact weighted_excursion hw n x y z u

lemma weighted_traceKernel {P : V → V → ℝ} {W : Finset V} {w : V → ℝ}
    (hw : ∀ x y, w x * P x y = w y * P y x) {x y : V}
    (hx : x ∈ W) (hy : y ∈ W) :
    w x * traceKernel P W x y = w y * traceKernel P W y x := by
  rw [traceKernel_eq_excursion hy, traceKernel_eq_excursion hx]
  rw [mul_add, mul_add, hw x y, weighted_excursion_sum (W := W) hw x y]

lemma traceKernel_row_sum {P : V → V → ℝ} {W : Finset V}
    (hP : ∀ x, ∑ z : V, P x z = 1)
    (hhit : ∀ z : V, z ∉ W → ∑ y ∈ W, hitOutside P W z y = 1)
    (x : V) :
    ∑ y ∈ W, traceKernel P W x y = 1 := by
  classical
  unfold traceKernel
  rw [Finset.sum_comm]
  calc
    _ = ∑ z : V, P x z := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z ∈ W
      · simp [hz, Finset.sum_ite_eq]
      · simp only [hz, ite_false]
        rw [← Finset.mul_sum, hhit z hz, mul_one]
    _ = 1 := hP x

def restrictedWeight (W : Finset V) (w : V → ℝ) (x : V) : ℝ :=
  if x ∈ W then w x / ∑ z ∈ W, w z else 0

lemma restrictedWeight_traceKernel {P : V → V → ℝ} {W : Finset V} {w : V → ℝ}
    (hw : ∀ x y, w x * P x y = w y * P y x) {x y : V}
    (hx : x ∈ W) (hy : y ∈ W) (hmass : ∑ z ∈ W, w z ≠ 0) :
    restrictedWeight W w x * traceKernel P W x y =
      restrictedWeight W w y * traceKernel P W y x := by
  have h := weighted_traceKernel (W := W) hw hx hy
  simp only [restrictedWeight, hx, hy, ite_true]
  field_simp [hmass]
  exact h

end

end KiwiLean.S0270
