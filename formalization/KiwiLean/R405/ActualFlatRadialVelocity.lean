import KiwiLean.R405.ActualFlatOrbitAgreement
import KiwiLean.R405.OriginalRationalNeighborhoods
import KiwiLean.R405.FlatAffineRegularIterateSpeed
import KiwiLean.R405.FlatLengthMultiplier
import KiwiLean.R405.FiniteOrbitExclusions
import KiwiLean.R405.ActualChordalCoordinates
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace KiwiLean.R405.FlatDifferential
open Set Filter Function Complex Polynomial MeasureTheory
open scoped OnePoint Topology
noncomputable section
local notation "S" => OnePoint ℂ

/-- At every regular point of an actual original spherical orbit, the
real chordal speed is bounded by the input density and velocity. This
uses an eventual equality in the true sphere, not merely an identity
at the sampled point. -/
theorem actual_flat_curve_velocity (p:GenuineRationalPair) (D:ℂ[X]) (dn:D≠0)
    (N:ℕ) {lam c:ℝ} (l0:0≤lam) (l1:lam≤1) (cp:0<c)
    (lower:∀ z:ℂ,D.eval z≠0→c/(1+normSq z)≤unitDensity N D z)
    (scale:∀ z:ℂ,p.Q.eval z≠0→D.eval z≠0→D.eval (affineMap p z)≠0→
      ‖deriv (affineMap p) z‖ * unitDensity N D (affineMap p z)=lam*unitDensity N D z)
    (n:ℕ) {γ:ℝ→ℂ} {t:ℝ} {w:ℂ} (ht:HasDerivAt γ w t)
    (good:∀ j≤n,(p.f^[j]) (γ t:S)∉flatOrbitBad p D) :
    ‖deriv (fun s:ℝ=>chordalRead ((p.f^[n]) (γ s:S))) t‖≤
      (6/c)*unitDensity N D (γ t)*‖w‖ := by
  let K : Set ℂ := {z | p.Q.eval z≠0 ∧ D.eval z≠0}
  have H (j:ℕ) (hj:j≤n) : ((affineMap p)^[j]) (γ t)∈K :=
    (affine_orbit_agrees p D j (γ t) (fun k hk=>good k (hk.trans hj))).2
  obtain ⟨V,hV,bV⟩ := flat_affine_regular_iterate_chordal_speed l0 l1 cp
    (ρ:=unitDensity N D) (K:=K)
    (fun z hz=>by unfold unitDensity; positivity)
    (fun z hz=>lower z hz.2)
    (fun z hz=>by
      have A:HasDerivAt (affineMap p) _ z := (affine_derivative_read p.P p.Q hz.1).hasDerivAt
      exact A.deriv ▸ A)
    (fun z hz hw=>scale z hz.1 hz.2 hw.2) n ht H
  have C : Continuous p.f := by
    simpa only [GenuineRationalPair.f,Function.iterate_one] using
      (original_rational_neighborhoods p.n p.P p.Q p.pd p.qd p.no_common p.top p.qne p.nonconstant 1).1
  have q : ∀ᶠ s in 𝓝 t,∀ j≤n,(p.f^[j]) (γ s:S)∉flatOrbitBad p D := by
    have B : IsOpen (flatOrbitBad p D)ᶜ := (flatOrbitBad_finite p D dn).isClosed.isOpen_compl
    have T (j:ℕ) (hj:j≤n) : ∀ᶠ s in 𝓝 t,(p.f^[j]) (γ s:S)∉flatOrbitBad p D := by
      have M : ContinuousAt (fun s:ℝ=>(p.f^[j]) (γ s:S)) t :=
        (C.iterate j).continuousAt.comp (OnePoint.continuous_coe.continuousAt.comp ht.continuousAt)
      exact M (B.mem_nhds (good j hj))
    have F (k:ℕ) (hk:k≤n) : ∀ᶠ s in 𝓝 t,∀ j≤k,(p.f^[j]) (γ s:S)∉flatOrbitBad p D := by
      induction k with
      | zero => simpa using T 0 (Nat.zero_le n)
      | succ k ih =>
        filter_upwards [ih (Nat.le_of_succ_le hk),T (k+1) hk] with s hA hB j hj
        rcases Nat.eq_or_lt_of_le hj with rfl|lt
        · exact hB
        · exact hA j (Nat.lt_succ_iff.mp lt)
    exact F n le_rfl
  have E : (fun s:ℝ=>chordalRead ((p.f^[n]) (γ s:S))) =ᶠ[𝓝 t]
      (fun s:ℝ=>chordalFinite (((affineMap p)^[n]) (γ s))) := by
    filter_upwards [q] with s hs
    rw [(affine_orbit_agrees p D n (γ s) hs).1]
    rfl
  rw [(hV.congr_of_eventuallyEq E).deriv]
  exact bV

#print axioms actual_flat_curve_velocity
end
end KiwiLean.R405.FlatDifferential
