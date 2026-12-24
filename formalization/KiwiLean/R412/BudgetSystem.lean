import KiwiLean.R412.MetricSystem

/-!
# R412: the exact rational volume and diameter constraints

Each selected descendant label has mass 1/L. Multiplying both
budgets by L gives unweighted sums even if different labels
charge the same vertex. Auxiliary diameters may be clipped to
[0,1] without changing the feasible metric projection.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive
open Threshold

variable {X I : Type*} {m L : ℕ} {A : Family I X}

structure Uniform (A : Family I X) (L : ℕ) : Prop where
  pos : 0 < L
  mass_eq : ∀ i ∈ A.labels, A.mass i = 1/(L:ℝ)

theorem Uniform.scale (h : Uniform A L) (g : I → ℝ) (T : ℝ) :
    (∑ i ∈ A.labels, A.mass i * g i ≤ T) ↔ (∑ i ∈ A.labels, g i ≤ (L:ℝ)*T) := by
  have hp : (0:ℝ) < L := by exact_mod_cast h.pos
  rw [← mul_le_mul_iff_right₀ hp, mul_sum]
  have he (i : I) (hi : i ∈ A.labels) : (L:ℝ) * (A.mass i * g i) = g i := by
    rw [h.mass_eq i hi]
    field_simp
  rw [sum_congr rfl he]

structure Gauge (A : Family I X) (f : X → X → ℝ) (d : I → ℝ) (T : ℝ) : Prop where
  range : ∀ i, d i ∈ Set.Icc (0:ℝ) 1
  bound : ∀ i ∈ A.labels, ∀ x ∈ A.points i, ∀ y ∈ A.points i, f x y ≤ d i
  total : ∑ i ∈ A.labels, A.mass i * d i ≤ T

variable {f : X → X → ℝ} {d : I → ℝ} {T : ℝ}

theorem Gauge.rows (h : Gauge A f d T) : DiameterRows A f T :=
  ⟨d,fun i _ => (h.range i).1,h.bound,h.total⟩

theorem DiameterRows.exists_gauge (h : DiameterRows A f T) (hc : ∀ x y, f x y ≤ 1) :
    ∃ d, Gauge A f d T := by
  obtain ⟨d,hn,hd,ht⟩ := h
  refine ⟨fun i => min 1 (max 0 (d i)),fun i => ⟨le_min zero_le_one (le_max_left ..),
    min_le_left ..⟩,fun i hi x hx y hy => le_min (hc x y)
      ((hd i hi x hx y hy).trans (le_max_right ..)),le_trans (sum_le_sum ?_) ht⟩
  intro i hi
  exact mul_le_mul_of_nonneg_left ((min_le_right ..).trans (max_le (hn i hi) le_rfl))
    (A.nonnegative i hi)

namespace Tests

def measures (A : Family I X) (f : X → X → Fin m) (z : I → X) (L : ℕ) (B : ℚ) :
    Tests X m :=
  fun x => ⟨[],A.labels.toList.map (fun i => f x (z i)),L*B-A.labels.card⟩

theorem holds_measures (h : Uniform A L) (f : X → X → Fin m) (z : I → X) (B : ℚ)
    (w : Fin m → ℝ) : (measures A f z L B).Holds w ↔
    ∀ x, ∑ i ∈ A.labels, A.mass i * (1-w (f x (z i))) ≤ (B:ℝ) := by
  apply forall_congr'
  intro x
  rw [h.scale (fun i => 1-w (f x (z i))),sum_sub_distrib]
  simp [measures,SparseRow.valid,cost,List.map_map,sum_map_toList,Function.comp_def]

abbrev GaugeRows (I X : Type*) := (I ⊕ I) ⊕ (I × X × X) ⊕ Unit

def diam (A : Family I X) (f : X → X → Fin m) (u : I → Fin m) (L : ℕ) (T : ℚ) :
    Tests (GaugeRows I X) m :=
  merge (between u 0 1)
    (merge (fun t => guard (t.1 ∈ A.labels ∧ t.2.1 ∈ A.points t.1 ∧ t.2.2 ∈ A.points t.1)
      ⟨[f t.2.1 t.2.2],[u t.1],0⟩)
      (fun _ => ⟨A.labels.toList.map u,[],L*T⟩))

theorem holds_diam (h : Uniform A L) (f : X → X → Fin m) (u : I → Fin m) (T : ℚ)
    (w : Fin m → ℝ) : (diam A f u L T).Holds w ↔
    Gauge A (fun x y => w (f x y)) (fun i => w (u i)) (T:ℝ) := by
  rw [diam,holds_merge,holds_between,holds_merge]
  simp only [Holds,Prod.forall,valid_guard]
  simp [SparseRow.valid,cost,List.map_map,sum_map_toList,Function.comp_def]
  constructor
  · rintro ⟨hr,hd,ht⟩
    exact ⟨hr,fun i hi x hx y hy => hd i x y hi hx hy,(h.scale _ _).mpr ht⟩
  · intro H
    exact ⟨H.range,fun i x y hi hx hy => H.bound i hi x hx y hy,(h.scale _ _).mp H.total⟩

end Tests
end KiwiLean.R412.Adaptive
