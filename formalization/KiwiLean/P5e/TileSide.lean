import KiwiLean.P5e.SideSpan
import KiwiLean.P5e.TileRealization

/-! Localize a closed-cell time witness to an outside piece. The
side includes its boundary, but interpolation uses strictly interior
horizontal values. -/
namespace KiwiLean.P5e.Spatial
open Finset Visits
noncomputable section

def Side (R pivot : ℕ) (b : Bool) (t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧
    (if b then (pivot:ℝ)+1 ≤ ((R^2:ℕ):ℝ)*t else ((R^2:ℕ):ℝ)*t ≤ pivot)

def Sample (R i : ℕ) (t : ℝ) : Prop :=
  i < R^2 ∧ i/((R^2:ℕ):ℝ) ≤ t ∧ t ≤ ((i:ℝ)+1)/((R^2:ℕ):ℝ)

variable {R pivot i : ℕ} {s : Finset ℕ} {b : Bool} {t u v : ℝ}

theorem Sample.unit (h : Sample R i t) (hR : 0 < R) : 0 ≤ t ∧ t ≤ 1 := by
  obtain ⟨hi,hl,hu⟩ := h
  refine ⟨le_trans (by positivity) hl,hu.trans ?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hi

theorem Sample.side (h : Sample R i t) (hR : 0 < R) (hi : i ∈ siblings s pivot b) :
    Side R pivot b t := by
  obtain ⟨h₁,h₂⟩ := h.unit hR
  refine ⟨h₁,h₂,?_⟩
  classical
  have hm := (mem_filter.mp hi).2
  have hp : (0:ℝ) < ((R^2:ℕ):ℝ) := by positivity
  cases b
  · have hh : (i:ℝ)+1 ≤ pivot := by exact_mod_cast (show i < pivot from hm)
    exact (by rw [mul_comm]; exact ((le_div_iff₀ hp).mp h.2.2).trans hh :
      ((R^2:ℕ):ℝ)*t ≤ pivot)
  · have hh : (pivot:ℝ)+1 ≤ i := by exact_mod_cast (show pivot < i from hm)
    exact (by rw [mul_comm]; exact hh.trans ((div_le_iff₀ hp).mp h.2.1) :
      (pivot:ℝ)+1 ≤ ((R^2:ℕ):ℝ)*t)

theorem Side.between (ht : Side R pivot b t) (hu : Side R pivot b u)
    (hl : t ≤ v) (hr : v ≤ u) : Side R pivot b v := by
  refine ⟨ht.1.trans hl,hr.trans hu.2.1,?_⟩
  cases b
  · exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans hu.2.2
  · exact le_trans ht.2.2 (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

variable {T : Type*} [LinearOrder T] {E : Set T}
  {Y τ : T → ℝ} {f : ℝ → ℝ} {X : ℝ → Plane} {z : Plane} {ρ : ℝ}

def agrees (E : Set T) (Y τ : T → ℝ) (f : ℝ → ℝ) (X : ℝ → Plane)
    (R pivot : ℕ) (b : Bool) (z : Plane) (ρ : ℝ) : Prop :=
  ∀ t ∈ E, Side R pivot b (τ t) →
    (X (τ t)).1 = z.1 + ρ*Y t ∧ (X (τ t)).2 = z.2 + ρ*f (Y t)

theorem agrees.realized (h : agrees E Y τ f X R pivot b z ρ)
    (hy : MonotoneOn Y E) (ht : StrictMono τ) (hp : 0 < ρ)
    {l r : T} (hl : l ∈ E) (hr : r ∈ E)
    (ha : Side R pivot b (τ l)) (hb : Side R pivot b (τ r)) :
    Realized X (Y '' E) f (Y l) (Y r) ρ ρ z := by
  apply Realized.of_order hy hl hr (ht.strictMonoOn _) hp
  intro t he ht₁ ht₂
  have hw := ha.between hb (ht ht₁).le (ht ht₂).le
  exact ⟨hw.1,hw.2.1,h t he hw⟩

#print axioms agrees.realized
end
end KiwiLean.P5e.Spatial