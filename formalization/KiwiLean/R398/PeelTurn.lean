import KiwiLean.R398.PeelRebase

/-!
# Single-tile local data

An arena specifies which quadrilateral pairs are physically marked
on a given state. For a triple near each of the two test triples we
need a single common legal reveal, with a continuation for each bit
color. Its seven mark displacements all use the same positive measure
and clock increment. No block tree or stopping rule is assumed here.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

structure PairNear (Q R : Quad) (a : ℝ) : Prop where
  reg : ‖Q.offsets - Cardy.regular‖ ≤ a
  sk : ‖R.offsets - skew‖ ≤ a

structure PairAccurate (Q R : Quad) (a : ℝ) : Prop where
  reg : |Q.prob - Phi Q.offsets| ≤ a
  sk : |R.prob - Phi R.offsets| ≤ a

structure Turn {ι : Type} (X : ι → Frame) (marked : ι → Quad → Quad → Prop)
    (i : ι) (Q R : Quad) (u : ℝ) where
  site : Site
  legal : available (X i).sites (X i).white site
  next : Bool → ι
  first : Bool → Quad
  second : Bool → Quad
  sites : ∀ c, (X (next c)).sites = keep (X i).sites site
  white : ∀ c, (X (next c)).white = advance (X i).white site c
  revealQ : ∀ c, Reveal Q (first c) site c
  revealR : ∀ c, Reveal R (second c) site c
  valid : ∀ c, marked (next c) (first c) (second c)
  arc : ∀ c, Arc u (dt (X i).state (X (next c)).state)
  other : ∀ c, (arc c).reflects (X i).state.angle ((X (next c)).state.angle - (arc c).tip)
  reg : ∀ c k, (arc c).carries 1 (Q.offsets k) ((first c).offsets k + (arc c).tip)
  sk : ∀ c k, (arc c).carries 1 (R.offsets k) ((second c).offsets k + (arc c).tip)

structure Arena (U : Set Site) (ε C p : ℝ) where
  pos : Type
  view : pos → Frame
  first : pos
  sites : (view first).sites = U
  exterior : (view first).white = Uᶜ
  starts : (view first).state = initial
  sound : ∀ i, (view i).Sound U
  marked : pos → Quad → Quad → Prop
  marks : ∀ i Q R, marked i Q R → Q.sites = (view i).sites ∧ R.sites = (view i).sites
  select : ∀ i, (view i).state.clock < log (radius U)/2 →
    ε < 2*π-(view i).state.angle → ∃ Q R, marked i Q R ∧ PairNear Q R (C*mesh ε^3)
  reveal : ∀ i Q R, marked i Q R → PairNear Q R (1/8) →
    (view i).state.clock ≤ log (radius U)/2 + 1/2 →
    ε/2 ≤ 2*π-(view i).state.angle → Nonempty (Turn view marked i Q R (mesh ε))
  cardy : ∀ i Q R, marked i Q R → PairNear Q R (1/8) →
    (view i).state.clock ≤ log (radius U)/2 + 1/2 → PairAccurate Q R (C*mesh ε^3)
  shortArc : ∀ i, (view i).state.clock < log (radius U)/2 →
    2*π-(view i).state.angle ≤ ε → Shield (view i) ε p

structure Fine (ε C : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/100
  thin : 72*mesh ε ≤ ε
  accurate : C*mesh ε^3 ≤ 1/16

theorem Fine.tiny {ε C : ℝ} (f : Fine ε C) : mesh ε ≤ 1/100 := by
  linarith only [f.thin,f.small]

theorem fine_eventually {q C : ℝ} (qp : 0 < q) (cp : 0 ≤ C) :
    ∀ᶠ R : ℝ in atTop, Fine (R^(-q)) C := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop qp).eventually (eventually_ge_atTop (100:ℝ)),
    layer_eventually qp (by norm_num : (36:ℝ) ≤ 36)
      (by positivity : 0 ≤ 8*C) (by norm_num : (3072:ℝ) ≤ 3072)] with R rp le layer
  have sm : R^(-q) ≤ 1/100 := by
    rw [rpow_neg (zero_le_one.trans rp),← one_div]
    exact one_div_le_one_div_of_le (by norm_num) le
  exact ⟨layer.1.positive,sm,by linarith only [layer.1.thin],by linarith only [layer.2]⟩

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
