import KiwiLean.R400.FixedActiveSeparation
import KiwiLean.R400.FixedStationarityFields
import KiwiLean.R400.FixedLocallyUnivalentMinimizer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Exact Schiffer feasibility interface and its stationary consequences

Only real linear combinations of the disk, critical-pole, and allowed
critical-double-pole fields are required. An actual competitor along
such a velocity must stay holomorphic on the original disk and keep
exactly the three labeled simple value-points there. No radius-one
restriction is imposed on these moving marks: it is used only after
a direction moves all three inward. The actual geometry then yields
one common set of weights for every critical point.
-/

namespace KiwiLean.R400.FixedSchifferStationarity

open Complex Set Metric Filter
open scoped Topology
open FixedActiveSeparation FixedStationarityFields
open FixedMarkedFactorization FixedLocallyUnivalentMinimizer
noncomputable section

abbrev Active (z : Fin 3 → ℂ) := {i : Fin 3 // ‖z i‖=1}

def markTriple (a b c : ℂ) : Fin 3 → ℂ := Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))

def schifferGenerators (R : ℝ) (f : ℂ → ℂ) : Set (ℂ → ℂ) :=
  {v | (∃ coeff : ℂ, v=diskField R coeff) ∨
    (∃ x : ℂ, x ∈ ball (0:ℂ) R ∧ deriv f x=0 ∧ ∃ coeff : ℂ, v=poleField R coeff x) ∨
    (∃ x : ℂ, x ∈ ball (0:ℂ) R ∧ deriv f x=0 ∧ deriv (deriv f) x=0 ∧
      ∃ coeff : ℂ, v=doublePoleField R coeff x)}

def schifferSpan (R : ℝ) (f : ℂ → ℂ) : Submodule ℝ (ℂ → ℂ) :=
  Submodule.span ℝ (schifferGenerators R f)

/-- Marks are simple, distinct and in the original disk, but may have moduli greater than one. -/
structure MovingMarks (R : ℝ) (g : ℂ → ℂ) (p : Fin 3 → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g (ball (0:ℂ) R)
  inDisk : ∀ i, p i ∈ ball (0:ℂ) R
  distinct : Function.Injective p
  zeros : ∀ z ∈ ball (0:ℂ) R, g z=0 ↔ z=p 0
  ones : ∀ z ∈ ball (0:ℂ) R, g z=1 ↔ z=p 1 ∨ z=p 2
  simple : ∀ i, deriv g (p i) ≠ 0

/-- The precise geometric input left for the Schiffer construction. This asks only for
first-order motion, not for analytic dependence of competitors on the parameter. -/
def FeasibleCriticalMotion (R : ℝ) (f : ℂ → ℂ) (z : Fin 3 → ℂ) : Prop :=
  ∀ v ∈ schifferSpan R f, ∃ p : ℝ → Fin 3 → ℂ,
    (∀ i, p 0 i=z i) ∧
    (∀ i, HasDerivAt (fun t => p t i) (-(v (z i))) 0) ∧
    ∀ᶠ t in nhds (0:ℝ), ∃ g : ℂ → ℂ, MovingMarks R g (p t)

def radialLinear (z : Fin 3 → ℂ) : (ℂ → ℂ) →ₗ[ℝ] (Active z → ℝ) where
  toFun v i := (v (z i.1)/z i.1).re
  map_add' u v := by ext i; simp [add_div]
  map_smul' r v := by
    ext i
    change (((r:ℂ)*v (z i.1))/z i.1).re = r*(v (z i.1)/z i.1).re
    rw [mul_div_assoc, re_ofReal_mul]

private theorem competitors_not_inward {R : ℝ} (large : 39<R) (minimum : NoBetterCompetitor R)
    {p : Fin 3→ℂ} {g : ℂ→ℂ} (valid : MovingMarks R g p) :
    ∃ i, 1≤‖p i‖ := by
  by_contra! contrary
  exact minimum g (p 0) (p 1) (p 2)
    ⟨large,valid.analytic,(contrary 0).le,(contrary 1).le,(contrary 2).le,
     (fun h => (by decide : (0:Fin 3) ≠ 1) (valid.distinct h)),
     (fun h => (by decide : (0:Fin 3) ≠ 2) (valid.distinct h)),
     (fun h => (by decide : (1:Fin 3) ≠ 2) (valid.distinct h)),
     valid.zeros,valid.ones,valid.simple 0,valid.simple 1,valid.simple 2⟩
    (contrary 0) (contrary 1) (contrary 2)

theorem weights_of_feasible_critical_motion {R : ℝ} {f : ℂ → ℂ} {a b c : ℂ}
    (marks : MarkedData R f a b c) (minimum : NoBetterCompetitor R)
    (feasible : FeasibleCriticalMotion R f (markTriple a b c)) :
    ∃ w : Active (markTriple a b c) → ℝ,
      (∀ i, 0≤w i) ∧ (∑ i, w i=1) ∧
      (∑ i : Active (markTriple a b c), (w i:ℂ)*markTriple a b c i.1=0) ∧
      ∀ x ∈ ball (0:ℂ) R, deriv f x=0 →
        Q (fun i : Active (markTriple a b c) => markTriple a b c i.1) w R x=0 ∧
        (deriv (deriv f) x=0 →
          deriv (Q (fun i : Active (markTriple a b c) => markTriple a b c i.1) w R) x=0) := by
  classical
  let z := markTriple a b c
  let S := (schifferSpan R f).map (radialLinear z)
  let allowed : (ℝ → Fin 3 → ℂ) → Prop := fun p =>
    ∀ᶠ t in nhds (0:ℝ), ∃ g : ℂ → ℂ, MovingMarks R g (p t)
  have inside (i : Fin 3) : ‖z i‖≤1 := by
    fin_cases i
    · exact marks.markA
    · exact marks.markB
    · exact marks.markC
  have noBetter (p : ℝ → Fin 3 → ℂ) (hp : allowed p) :
      ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), ∃ i, 1 ≤ ‖p t i‖ := by
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with t ht
    obtain ⟨g,hg⟩ := ht
    exact competitors_not_inward marks.radius minimum hg
  have feasibleRadial (d : Active z → ℝ) (hd : d∈S) :
      ∃ p, allowed p ∧ (∀ i, p 0 i=z i) ∧
        (∀ i, ContinuousAt (fun t => p t i) 0) ∧
        ∀ i : Active z, HasDerivAt (fun t => ‖p t i.1‖^2) (-2*d i) 0 := by
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hd
    obtain ⟨p,start,dp,hp⟩ := feasible v hv
    exact ⟨p,hp,start,fun i => (dp i).continuousAt,
      fun i => radial_square_deriv (start i.1) i.property (dp i.1)⟩
  obtain ⟨w,negs,mass,stationary⟩ := stationary_active_weights z inside S allowed noBetter feasibleRadial
  have stationaryField (v : ℂ→ℂ) (hv : v∈schifferGenerators R f) :
      ∑ i : Active z, w i*(v (z i.1)/z i.1).re=0 :=
    stationary (radialLinear z v) (Submodule.mem_map_of_mem (Submodule.subset_span hv))
  have large : 1<R := by linarith [marks.radius]
  let q : Active z→ℂ := fun i => z i.1
  have unit (i : Active z) : ‖q i‖=1 := i.property
  have moment : ∑ i : Active z, (w i:ℂ)*q i=0 :=
    disk_moment_of_stationarity q w unit large
      (fun coeff => stationaryField _ (Or.inl ⟨coeff,rfl⟩))
  refine ⟨w,negs,mass,moment,?_⟩
  intro x xIn critical
  have normIn : ‖x‖<R := by simpa only [mem_ball,dist_zero_right] using xIn
  have avoid (i : Active z) : x ≠ q i := by
    intro eq
    have nz (j : Fin 3) : deriv f (z j) ≠ 0 := by
      fin_cases j
      · exact marks.simpleA
      · exact marks.simpleB
      · exact marks.simpleC
    rw [eq] at critical
    exact nz i.1 critical
  refine ⟨Q_zero_of_pole_stationarity q w unit large normIn (fun coeff => ?_),?_⟩
  · exact stationaryField _ (Or.inr (Or.inl ⟨x,xIn,critical,coeff,rfl⟩))
  · intro multiple
    exact Q_deriv_zero_of_double_pole_stationarity q w unit large normIn avoid
      (fun coeff => stationaryField _ (Or.inr (Or.inr ⟨x,xIn,critical,multiple,coeff,rfl⟩)))

end
end KiwiLean.R400.FixedSchifferStationarity
