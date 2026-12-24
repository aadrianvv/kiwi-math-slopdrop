import KiwiLean.R412.ShortRows
import KiwiLean.R412.ObservedRanges

/-!
# R412: the signed oscillation block of (L3)

One extra column per label and site suffices. The inequalities
cover supports with empty intersections and use the exact finite
oscillations in the geometric completion. All auxiliary columns
can be taken in [0,2].
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive
open Threshold

variable {X I : Type*} {m L b : ℕ} {A : Family I X}

structure Swing (A : Family I X) (v : X → ℝ) (u : I → ℝ) (K : ℝ) : Prop where
  range : ∀ i, u i ∈ Set.Icc (0:ℝ) 2
  bound : ∀ i ∈ A.labels, ∀ x ∈ A.points i, ∀ y ∈ A.points i, v x - v y ≤ u i
  total : ∑ i ∈ A.labels, A.mass i * u i ≤ 2*K

namespace Swing
variable {v : X → ℝ} {u : I → ℝ} {K : ℝ}

theorem pay (h : Swing A v u K) :
    ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) v ≤ 2*K := by
  refine le_trans (sum_le_sum ?_) h.total
  exact fun i hi => mul_le_mul_of_nonneg_left (osc_le (h.range i).1 (h.bound i hi))
    (A.nonnegative i hi)

theorem exact_width (hv : ∀ x, |v x| ≤ 1) (F : Finset X) :
    oscillation F v ∈ Set.Icc (0:ℝ) 2 :=
  ⟨osc_nonnegative _ _,osc_le (by norm_num) (fun x _ y _ => by
    linarith [(abs_le.mp (hv x)).2,(abs_le.mp (hv y)).1])⟩

theorem canonical (hv : ∀ x, |v x| ≤ 1)
    (h : ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) v ≤ 2*K) :
    Swing A v (fun i => oscillation (A.points i) v) K :=
  ⟨fun _ => exact_width hv _,fun _ _ _ hx _ hy => sub_le_osc v hx hy,h⟩

end Swing

namespace Tests

def swingMatrix (A : Family I X) (v : X → Fin m) (u : I → Fin m) (L : ℕ) (K : ℚ) :
    Tests (GaugeRows I X) m :=
  merge (between u 0 2)
    (merge (fun t => guard (t.1 ∈ A.labels ∧ t.2.1 ∈ A.points t.1 ∧ t.2.2 ∈ A.points t.1)
      ⟨[v t.2.1],[v t.2.2,u t.1],0⟩)
      (fun _ => ⟨A.labels.toList.map u,[],L*(2*K)⟩))

theorem holds_swingMatrix (h : Uniform A L) (v : X → Fin m) (u : I → Fin m) (K : ℚ)
    (w : Fin m → ℝ) : (swingMatrix A v u L K).Holds w ↔
      Swing A (fun x => w (v x)) (fun i => w (u i)) (K:ℝ) := by
  rw [swingMatrix,holds_merge,holds_between,holds_merge]
  simp only [Holds,Prod.forall,valid_guard]
  simp [SparseRow.valid,cost,List.map_map,sum_map_toList,Function.comp_def]
  constructor
  · rintro ⟨hr,hd,ht⟩
    exact ⟨hr,fun i hi x hx y hy => by linarith [hd i x y hi hx hy],(h.scale _ _).mpr ht⟩
  · intro H
    exact ⟨H.range,fun i x y hi hx hy => by linarith [H.bound i hi x hx y hy],(h.scale _ _).mp H.total⟩

theorem short_swingMatrix (v : X → Fin m) (u : I → Fin m)
    {K : ℚ} (ha : A.labels.card ≤ 2^b) (hb : 4 ≤ 2^b) (h : Short b (L*(2*K))) :
    (swingMatrix A v u L K).ShortRows b := by
  rw [swingMatrix]
  have h2 : Short b 2 := by simpa using Short.nat (b := b) (n := 2) (by omega)
  apply ShortRows.merge (short_between _ Short.zero h2)
  apply ShortRows.merge
  · intro j
    apply short_guard
    exact ⟨show 3 ≤ 2^b by omega,Short.zero⟩
  · exact fun _ => ⟨by simpa using ha,h⟩

end Tests
end KiwiLean.R412.Adaptive
