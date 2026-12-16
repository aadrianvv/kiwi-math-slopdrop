import KiwiLean.R412.ForestPrecision
import KiwiLean.R412.ProjectionStar

/-!
# R412: the forest instance through adaptive clock search

The equality is for the prescribed recursive rational search
with any implementing schedule of carriers and partitions. The
hidden witness supplies projected geometry, not an LP answer,
clock, order, profile budget or successful search transcript.
Basic optimum selection is existential, not a time bound.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Markers

variable {X J I B L E : Type*} [Fintype X] [DecidableEq X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] (R : Scheme X J I B L E)

def Solved : Prop :=
  let S := R.sheet
  let P := S.matrix S.indices
  let a := cutBound R.N (Fintype.card X)
  (∃ p : Point S.size → History X R.M, S.Implements S.indices R.aux R.b p) ∧
  ∃ lp : Point S.size → Point S.size,
    LinearOracle P.feasible lp ∧ (∀ c, P.basic (lp c)) ∧
    ∀ p : Point S.size → History X R.M, S.Implements S.indices R.aux R.b p →
    ∃ (z : Point S.size) (C : Clock X (J×I×X) R.M R.N S.size),
      Adaptive.search lp (Clock.attempt R.N (S.coor S.indices) univ.toList
        (fun _ : Unit => p) (fun _ _ _ => ())) a (outer S.size a) () (lp (fun _ => 0))
          = some ((),z) ∧
      P.feasible z ∧ Precision z (solutionBits S.size (S.height S.size) (Tests.blockBits R.enc) a) ∧
      S.Output S.indices R.aux R.b z C ∧ C.Complete (p z) ∧
      (∀ x y, pdist ((p z).previous 0) x y = 0) ∧ C.Passing (p z) ∧
      ∀ j ≤ R.N, ∀ u v, pdist (C.delta (p z) j) u v < C.u j → C.base j u v < 1/4

variable {R} {Y U P : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [Fintype U] [Fintype P] {F : Interpolation R.graph Y} {T : Host Y E} {W : B → Type*}
  {axis : E → ProjectionAxis X R.D}

theorem Checks.solve (H : R.Checks) (hg : R.graph.Connected)
    (H₁ : TreeList R.graph R.trees R.W) (A : AnchorClasses R.graph R.anchor R.radius R.D P)
    (V : Tracks F T R.D U)
    (hb : 1 ≤ R.b) (hΔ : 1 ≤ R.Δ) (hw : 1 ≤ R.W) (hd : 1 ≤ R.D)
    (hu : Fintype.card U ≤ R.b) (hp : Fintype.card P ≤ 4*R.b)
    (he : Fintype.card E ≤ R.b)
    (hl : ∀ x y, dist (F.send x) (F.send y) ≤ 5 → gd R.graph x y ≤ R.D)
    (Z : R.plan.Projections T axis F.send W)
    (sites : ∀ e, (axis e).Sites (R.steps e))
    (hag : ∀ e, R.ruler e =
      (sites e).ruler (R.ruler e).paired (R.ruler e).tied (R.ruler e).norm_ge)
    (hj : ∀ e x y, (R.ruler e).paired.Adj x y → |(axis e).t x - (axis e).t y| ≤ 1)
    (hz : ∀ e x y, (R.ruler e).tied x y → (axis e).t x = (axis e).t y)
    (ht : ∀ e, F.Projects R.sheet.labels (R.support e) (axis e).t (T.atPos e)) :
    R.Solved := by
  obtain ⟨x⟩ := hg.nonempty
  have hn := Fintype.card_pos_iff.mpr hg.nonempty
  have h := data H₁ hg A V hb hΔ hw hd hu hp he hl
  have Q : R.sheet.Transport F T :=
    R.plan.transport (S := R.sheet) (G := F) (axis := axis) rfl Z.centered sites hag hj hz ht
  obtain ⟨ha,hL,hK,hs,hb'⟩ := R.precision hn
  have M := H.schedule x
  exact R.plan.transport_search (S := R.sheet) (k := R.k) rfl H.gates H.auxiliary H.sides
    H.paths (by exact_mod_cast H.allowance) M.stop M.count M.size M.radix_eq h Q x
    (ScaleTable.depth_pos R.b hn) (ScaleTable.cardinal R.b) ha hL hK hs hb'

end KiwiLean.R412.Routing.Scheme
