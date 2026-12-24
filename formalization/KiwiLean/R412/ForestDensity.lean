import KiwiLean.R412.ForestGeometry
import KiwiLean.R412.ForestAligned
import KiwiLean.R412.ClockWeights

/-!
# R412: observed-band density on the final coherent trial metric

All constants here are functions of the finite scheme alone.
In particular no bound on the center charges, the minimization,
the weight of wrapping labels or the diameter enlargement is
a premise of the result.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Bump.Parameters Bump.Clock Markers Tuples

variable {X J I E : Type*} {B L : Type} [Fintype X] [DecidableEq X] [Fintype J] [Fintype I]
  [Nonempty I] [Fintype E] [Fintype L] [DecidableEq L] (R : Scheme X J I B L E)

def densityFactor : ℝ :=
  let ε := lam R.M R.b/(10*R.b)
  let c := (1000000:ℝ)*R.Δ
  let p := Fintype.card (Charts.Group E) * (18000000*c*R.b/ε)
  let w := Fintype.card (Fin (R.N+1) × Charts.Group E) * (200/ε)
  w+(2*c*R.b+200*R.Δ)*max (20*scaleCost R.M R.b)
    ((R.N+1:ℝ)*(p+bumpCost R.M R.b))

variable {R} (T : R.Trial) (H : R.LocalTests)

namespace Trial

def profileChart := T.O.bundle (Δ := R.Δ) (by exact_mod_cast H.delta) R.sheet.radial

theorem chart_valid : (T.profileChart H).Valid T.C :=
  T.O.bundle_valid rfl H.incidence.subs H.gates H.situated _ H.norm H.span R.sheet.radial

theorem chart_coherent : (T.profileChart H).Coherent T.C T.W T.D :=
  T.O.coherent rfl H.incidence H.flats H.edge_count _ H.span
    (fun _ _ x hx z hz => H.near x z (H.in_label hx hz)) T.joint

theorem cost_eq : (T.profileChart H).densityCost T.C = R.densityFactor := by
  unfold Charts.densityCost Charts.initialCost Charts.crossingCost
  rw [T.O.b_eq]
  rfl

theorem budget_eq : T.C.K = (R.budget:ℝ) := by
  rw [T.O.K_eq]
  exact Rat.cast_natCast _

include H

theorem distance (x z : X) :
    pdist T.D x z ≤ gd R.graph x z ∧ gd R.graph x z ≤ Fintype.card X :=
  H.lipschitz T.O T.complete T.start T.joint x z

theorem density {r t : ℝ} (hr : 1 ≤ r) (ht : r ≤ t) (x : X) (U : Finset (J×I×X))
    (hu : U ⊆ R.sheet.labels.labels) (hz : ∀ i ∈ U, pdist T.D x (labelVertex i) ≤ t)
    (hd : ∀ i ∈ U, size T.D (R.sheet.labels.points i) ∈ Set.Ico r (2*r)) :
    ∑ i ∈ U, R.sheet.labels.mass i ≤ R.densityFactor * R.budget * t / r := by
  have he := (T.chart_coherent H).density (x := x) (U := U) (T.chart_valid H) T.O.input T.complete
    T.start T.passing T.O.volume hr ht
  rw [T.O.labels,T.cost_eq H,T.budget_eq] at he
  exact he hu hz hd

theorem ball_bound {r : ℝ} (hr : 1 ≤ r) :
    BallBound (observed R.sheet.labels labelVertex T.D r) (pdist T.D) r
      (R.densityFactor*R.budget) := by
  have he := (T.chart_coherent H).ball_bound (T.chart_valid H) T.O.input T.complete
    T.start T.passing T.O.volume hr
  rw [T.O.labels,T.cost_eq H,T.budget_eq] at he
  exact he

end Trial
end KiwiLean.R412.Routing.Scheme
