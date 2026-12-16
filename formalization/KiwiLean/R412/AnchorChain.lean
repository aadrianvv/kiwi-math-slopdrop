import KiwiLean.R412.GreedyPrimaries

/-!
# R412: the geodesic anchor chain and expansion by fifty indices

Only consecutive spacing is required, with no lower gap in the
single-short-path case. Derive coarse coverage and both conversions
between site-index distance and the coarse coordinate.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Threshold

structure Chain (X : Type*) (n : ℕ) (D : ℝ) where
  raw : RawNet X (Fin (n+1))
  ρ : X → ℝ
  site : Fin (n+1) → X
  metric : PseudoMetricSpace X
  unit_pos : 0 < D
  first : site 0 = raw.left
  last : site (Fin.last n) = raw.right
  origin : ρ raw.left = 0
  bounds : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ ρ raw.right
  steps : ∀ i : Fin n,
    0 ≤ ρ (site i.succ) - ρ (site i.castSucc) ∧ ρ (site i.succ) - ρ (site i.castSucc) ≤ 64*D
  gaps : n ≤ 1 ∨ ∀ i : Fin n, 32*D ≤ ρ (site i.succ) - ρ (site i.castSucc)
  ordered : ∀ x y z, ρ x + 10*D < ρ y → ρ y + 10*D < ρ z →
    max (pdist metric x y) (pdist metric y z) ≤ pdist metric x z
  signed_left : ∀ i x, ρ x + 10*D < ρ (site i) → raw.value i x = -pdist metric (site i) x
  signed_right : ∀ i x, ρ (site i) + 10*D < ρ x → raw.value i x = pdist metric (site i) x
  increasing : ∀ i x y, ρ x + 10*D < ρ y → raw.value i x ≤ raw.value i y

namespace Chain

variable {X : Type*} {n : ℕ} {D ε : ℝ} (C : Chain X n D)

def r (i : Fin (n+1)) := C.ρ (C.site i)

theorem span {L : ℝ} (hl : ∀ i : Fin n, L ≤ C.r i.succ - C.r i.castSucc)
    {i j : Fin (n+1)} (h : i ≤ j) :
    L*((j.val:ℝ)-i.val) ≤ C.r j-C.r i ∧ C.r j-C.r i ≤ 64*D*((j.val:ℝ)-i.val) := by
  induction j using Fin.induction with
  | zero =>
    have he : i = 0 := le_antisymm h (Fin.zero_le _)
    simp [he]
  | succ j ih =>
    by_cases he : i = j.succ
    · simp [he]
    have hj : i < j.succ := lt_of_le_of_ne h he
    have h' : i ≤ j.castSucc := Nat.le_of_lt_succ (show i.val < j.val+1 from hj)
    have hu : C.r j.succ - C.r j.castSucc ≤ 64*D := (C.steps j).2
    have hh := hl j
    obtain ⟨hl',hu'⟩ := ih h'
    simp only [Fin.val_castSucc] at hl' hu'
    rw [Fin.val_succ,Nat.cast_succ]
    constructor <;> linarith

theorem abs_span {L : ℝ} (hl : ∀ i : Fin n, L ≤ C.r i.succ - C.r i.castSucc)
    (i j : Fin (n+1)) :
    L * |(i.val:ℝ)-j.val| ≤ |C.r i-C.r j| ∧ |C.r i-C.r j| ≤ 64*D * |(i.val:ℝ)-j.val| := by
  have hh (i j : Fin (n+1)) (h : i ≤ j) :
      L * |(j.val:ℝ)-i.val| ≤ |C.r j-C.r i| ∧ |C.r j-C.r i| ≤ 64*D * |(j.val:ℝ)-i.val| := by
    have hr := (C.span (L := 0) (fun k => (C.steps k).1) h).1
    rw [zero_mul] at hr
    rw [abs_of_nonneg hr,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (i.val:ℝ) ≤ j.val))]
    exact C.span hl h
  rcases le_total i j with h|h
  · rw [abs_sub_comm,abs_sub_comm (C.r i)]
    exact hh i j h
  · exact hh j i h

theorem cover {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ C.ρ C.raw.right) :
    ∃ i, u ≤ C.r i ∧ C.r i ≤ u+64*D := by
  suffices hh : ∀ j, u ≤ C.r j → ∃ i, u ≤ C.r i ∧ C.r i ≤ u+64*D from
    hh (Fin.last n) (by simpa only [r,C.last] using hv)
  intro j hj
  induction j using Fin.induction with
  | zero =>
    refine ⟨0,hj,?_⟩
    rw [r,C.first,C.origin]
    linarith [C.unit_pos]
  | succ k ih =>
    rcases le_or_gt u (C.r k.castSucc) with hk|hk
    · exact ih hk
    · have hstep : C.r k.succ - C.r k.castSucc ≤ 64*D := (C.steps k).2
      exact ⟨k.succ,hj,by linarith⟩

def owners (ε : ℝ) : Finset (Fin (n+1)) :=
  insert (Fin.last n) (primaries C.metric C.site ε)

def selected (ε : ℝ) := univ.filter fun i : Fin (n+1) =>
  ∃ j ∈ C.owners ε, |(i.val:ℝ)-j.val| ≤ 50

theorem owner_selected {j : Fin (n+1)} (hj : j ∈ C.owners ε) : j ∈ C.selected ε :=
  mem_filter.mpr ⟨mem_univ _,j,hj,by simp⟩

theorem near_selected {i j : Fin (n+1)} (hj : j ∈ C.owners ε) (h : |C.r i-C.r j| ≤ 1600*D) :
    i ∈ C.selected ε := by
  refine mem_filter.mpr ⟨mem_univ _,j,hj,?_⟩
  rcases C.gaps with hn|hg
  · have hi : (i.val:ℝ) ≤ 1 := by exact_mod_cast (show i.val ≤ 1 by omega)
    have hj : (j.val:ℝ) ≤ 1 := by exact_mod_cast (show j.val ≤ 1 by omega)
    exact abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) j.val],
      by linarith [Nat.cast_nonneg (α := ℝ) i.val]⟩
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < 32*D by linarith [C.unit_pos])
    exact ((C.abs_span hg i j).1.trans h).trans (le_of_eq (by ring))

end Chain

end KiwiLean.R412.Threshold
