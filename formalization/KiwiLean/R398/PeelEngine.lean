import KiwiLean.R398.PeelChartHit

/-!
# Local geometric inputs sufficient for the power transform

No block-level movement estimates are postulated, and the terminal
probability input concerns only one fixed-ratio ring at a time.
The plan and all its finite history labels are consequences.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

def Shield (X : Frame) (ε p : ℝ) : Prop :=
  ∃ g : Gauge X.sites X.white ε, Blocked X.sites g.coord (4*ε) (√ε) p

structure Engine (U : Set Site) (ε C p : ℝ) where
  pos : Type
  view : pos → Frame
  first : pos
  sites : (view first).sites = U
  exterior : (view first).white = Uᶜ
  starts : (view first).state = initial
  sound : ∀ i, (view i).Sound U
  openArc : ∀ i, (view i).state.clock < log (radius U)/2 →
    ε < 2*π-(view i).state.angle → Nonempty (Segment view i ε C)
  shortArc : ∀ i, (view i).state.clock < log (radius U)/2 →
    2*π-(view i).state.angle ≤ ε → Shield (view i) ε p

def ringBudget (p : ℝ) : ℝ := max 6 (128^(2*ringExponent p))

theorem Engine.decision {U : Set Site} {ε C p K A : ℝ} (E : Engine U ε C p)
    (pos : 0 < p) (gap : p < 1) (tiny : ε ≤ 1/100)
    (size : Layer ε K A) (large : 3072 ≤ A) (bound : C ≤ A)
    (small : C*mesh ε^3 ≤ 1/2) (i : E.pos) :
    Nonempty (Decision U E.view i ε K A (ringBudget p) (ringExponent p)) := by
  rcases lt_or_ge (E.view i).state.clock (log (radius U)/2) with early|late
  · rcases lt_or_ge ε (2*π-(E.view i).state.angle) with long|short
    · obtain ⟨s⟩ := E.openArc i early long
      exact ⟨.go early.le (s.round size large bound small)⟩
    · obtain ⟨g,block⟩ := E.shortArc i early short
      refine ⟨.halt (Or.inr ⟨short,g.chart,?_⟩)⟩
      exact (g.breach_power size.positive tiny pos gap block).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg size.positive.le _))
  · exact ⟨.halt (Or.inl late)⟩

def Engine.plan {U : Set Site} {ε C p K A : ℝ} (E : Engine U ε C p)
    (pos : 0 < p) (gap : p < 1) (tiny : ε ≤ 1/100)
    (size : Layer ε K A) (large : 3072 ≤ A) (bound : C ≤ A)
    (small : C*mesh ε^3 ≤ 1/2) :
    Plan U ε K A (ringBudget p) (ringExponent p) where
  pos := E.pos
  view := E.view
  first := E.first
  sites := E.sites
  exterior := E.exterior
  starts := E.starts
  sound := E.sound
  rule i := Classical.choice (E.decision pos gap tiny size large bound small i)

def EnginePower : Prop :=
  ∃ q C p R₀ : ℝ, 0 < q ∧ 0 ≤ C ∧ 0 < p ∧ p < 1 ∧
    ∀ U : Set Site, Domain U → R₀ ≤ radius U → Nonempty (Engine U (radius U ^ (-q)) C p)

theorem EnginePower.plan (h : EnginePower) : PlanPower := by
  obtain ⟨q,C,p,R₀,qp,cp,pos,gap,build⟩ := h
  let A := max 3072 C
  have large : 3072 ≤ A := le_max_left _ _
  refine ⟨q,ringExponent p,A,ringBudget p,36,qp,ringExponent_pos pos gap,
    by linarith only [large],le_max_left _ _,?_⟩
  intro K high
  obtain ⟨N,hn⟩ := eventually_atTop.mp (layer_eventually qp high cp large)
  obtain ⟨T,ht⟩ := eventually_atTop.mp ((tendsto_rpow_atTop qp).eventually
    (eventually_ge_atTop (100:ℝ)))
  refine ⟨max R₀ (max 1 (max T N)),?_⟩
  intro U dom big
  obtain ⟨r,big⟩ := max_le_iff.mp big
  obtain ⟨rp,big⟩ := max_le_iff.mp big
  obtain ⟨t,n⟩ := max_le_iff.mp big
  obtain ⟨E⟩ := build U dom r
  have tiny : radius U ^ (-q) ≤ 1/100 := by
    rw [rpow_neg (zero_le_one.trans rp),← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (ht _ t)
  exact ⟨E.plan pos gap tiny (hn _ n).1 large (le_max_right _ _) (hn _ n).2⟩

theorem EnginePower.transform_power (h : EnginePower) :
    ∃ c : ℝ, 0 < c ∧ TransformPower c := h.plan.transform_power

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
