import KiwiLean.R412.StarCharts
import Mathlib.Data.Fintype.Option

/-!
# R412: the metric update at one clock level

Take the actual finite maximum of the preceding pseudometric, the
quotient profile distance, and every localized coordinate. The two
distinguished components keep the maximum defined even in the
absence of any bump coordinates.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Bump

variable {X J : Type*} (P Q : PseudoMetricSpace X) (f : J → X → ℝ)

def component : Option (Option J) → X → X → ℝ
  | none => pdist P
  | some none => pdist Q
  | some (some i) => fun x y => |f i x - f i y|

theorem component_zero (k : Option (Option J)) (x : X) : component P Q f k x x = 0 := by
  rcases k with _|(_|i) <;> simp [component,pdist_zero]

theorem component_symm (k : Option (Option J)) (x y : X) :
    component P Q f k x y = component P Q f k y x := by
  rcases k with _|(_|i)
  · exact pdist_sym _ _ _
  · exact pdist_sym _ _ _
  · exact abs_sub_comm _ _

theorem component_tri (k : Option (Option J)) (x y z : X) :
    component P Q f k x z ≤ component P Q f k x y + component P Q f k y z := by
  rcases k with _|(_|i)
  · exact pdist_tri _ _ _ _
  · exact pdist_tri _ _ _ _
  · exact abs_sub_le _ _ _

variable [Fintype J]

def updateDist (x y : X) := univ.sup' univ_nonempty fun k => component P Q f k x y

theorem component_le (x y : X) (k : Option (Option J)) :
    component P Q f k x y ≤ updateDist P Q f x y :=
  le_sup' (fun k => component P Q f k x y) (mem_univ k)

@[instance_reducible] def update : PseudoMetricSpace X where
  dist := updateDist P Q f
  dist_self x := by
    obtain ⟨k,_,he⟩ := univ.exists_mem_eq_sup' univ_nonempty fun k => component P Q f k x x
    exact he.trans (component_zero _ _ _ _ _)
  dist_comm x y := by
    unfold updateDist
    simp_rw [component_symm P Q f _ x y]
  dist_triangle x y z := sup'_le _ _ fun k _ => (component_tri P Q f k x y z).trans
    (add_le_add (component_le _ _ _ _ _ k) (component_le _ _ _ _ _ k))

theorem update_le {x y : X} {r : ℝ} :
    pdist (update P Q f) x y ≤ r ↔
      pdist P x y ≤ r ∧ pdist Q x y ≤ r ∧ ∀ j, |f j x - f j y| ≤ r := by
  constructor
  · intro h
    exact ⟨(component_le P Q f x y none).trans h,(component_le P Q f x y (some none)).trans h,
      fun i => (component_le P Q f x y (some (some i))).trans h⟩
  · intro h
    apply sup'_le univ_nonempty
    rintro (_|(_|i)) _
    · exact h.1
    · exact h.2.1
    · exact h.2.2 i

theorem update_dominates (x y : X) :
    pdist P x y ≤ pdist (update P Q f) x y ∧
    pdist Q x y ≤ pdist (update P Q f) x y ∧
    ∀ j, |f j x - f j y| ≤ pdist (update P Q f) x y :=
  (update_le P Q f).mp le_rfl

theorem update_witness {x y : X} {R : ℝ} (h : R ≤ pdist (update P Q f) x y)
    (hp : pdist P x y < R) (hq : pdist Q x y < R) : ∃ j, R ≤ |f j x - f j y| := by
  obtain ⟨k,_,he⟩ := univ.exists_mem_eq_sup' univ_nonempty fun k => component P Q f k x y
  have hh := h.trans he.le
  rcases k with _|(_|i)
  · exact (hp.not_ge hh).elim
  · exact (hq.not_ge hh).elim
  · exact ⟨i,hh⟩

end KiwiLean.R412.Bump
