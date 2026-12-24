import KiwiLean.R412.CoarseProjection

/-!
# R412: the observable order from passage witnesses

Work in one lifted edge support. Both endpoints and all
auxiliaries are allowed to project to tied positions. A reversed
strict pair would have to be interior, where the two passage
inequalities contradict the order gap.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Adaptive
open Coarse

structure ProjectionAxis (X : Type*) (D : ℝ) where
  d : PseudoMetricSpace X
  left : X
  right : X
  t : X → ℝ
  length : ℝ
  hd : 0 < D
  origin : t left = 0
  finish : t right = length
  bounds : ∀ x, 0 ≤ t x ∧ t x ≤ length
  lo : ∀ x, t x = 0 → passes d D x right left
  hi : ∀ x, t x = length → passes d D x left right
  cross : ∀ x y, 0 < t y → t y < t x → t x < length →
    passes d D left x y ∧ passes d D right y x

namespace ProjectionAxis

variable {X : Type*} {D : ℝ} (A : ProjectionAxis X D)

def ρ (x : X) := rho A.d A.left A.right x

@[simp] theorem start : A.ρ A.left = 0 := by
  simp only [ρ,rho,pdist_zero,pdist_sym A.d A.right A.left]
  ring

@[simp] theorem stop : A.ρ A.right = pdist A.d A.left A.right := by
  simp only [ρ,rho,pdist_zero]
  ring

theorem limits (x : X) : 0 ≤ A.ρ x ∧ A.ρ x ≤ A.ρ A.right := by
  rw [A.stop]
  exact ⟨rho_nonneg ..,rho_le ..⟩

theorem endpoint_low (x : X) (h : A.t x = 0) : A.ρ x ≤ 5*D :=
  near_endpoint A.d (A.lo x h)

theorem endpoint_high (x : X) (h : A.t x = A.length) : A.ρ A.right ≤ A.ρ x + 5*D := by
  have he := near_endpoint A.d (A.hi x h)
  rw [rho_reverse A.d A.left A.right] at he
  rw [A.stop]
  unfold ρ
  linarith

theorem ordered (x y : X) (h : A.ρ x+10*D < A.ρ y) : A.t x ≤ A.t y := by
  by_contra! hne
  have hy : 0 < A.t y := (A.bounds y).1.lt_of_ne (by
    intro he
    linarith [A.endpoint_low y he.symm,A.hd,(A.limits x).1])
  have hx : A.t x < A.length := (A.bounds x).2.lt_of_ne (by
    intro he
    linarith [A.endpoint_high x he,A.hd,(A.limits y).2])
  obtain ⟨hu,hv⟩ := A.cross x y hy hne hx
  exact h.not_ge (reverse_order A.d hu hv)

def before (x y : X) := x = A.left ∨ y = A.right ∨ A.ρ x+10*D < A.ρ y

theorem before_le {x y : X} (h : A.before x y) : A.t x ≤ A.t y := by
  rcases h with rfl|rfl|h
  · rw [A.origin]
    exact (A.bounds _).1
  · rw [A.finish]
    exact (A.bounds _).2
  exact A.ordered _ _ h

structure Sites (n : ℕ) where
  atSite : Fin (n+1) → X
  first : atSite 0 = A.left
  last : atSite (Fin.last n) = A.right
  steps : ∀ i : Fin n,
    0 ≤ A.ρ (atSite i.succ) - A.ρ (atSite i.castSucc) ∧
    A.ρ (atSite i.succ) - A.ρ (atSite i.castSucc) ≤ 64*D
  gaps : n ≤ 1 ∨ ∀ i : Fin n, 32*D ≤ A.ρ (atSite i.succ) - A.ρ (atSite i.castSucc)

end ProjectionAxis
end KiwiLean.R412.Adaptive
