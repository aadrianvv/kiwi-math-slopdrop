import KiwiLean.R404.DriveArcObservation
import KiwiLean.R404.DriveTestMean
import KiwiLean.R404.DriveGridLaw

/-! Weak convergence for restricted physical components read in the
initial chart. The ambient domains and angular widths may vary, as
can the test functions provided they converge along every sequence
with a pointed kernel limit. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

open Polygon

theorem region_local {V W : Set Site} : Reads V (region V W) := by
  intro ω ν he
  have eq : openSites ω ∩ V = openSites ν ∩ V := by
    ext x
    exact ⟨fun h => ⟨(he x h.2).symm.trans h.1,h.2⟩,
      fun h => ⟨(he x h.2).trans h.1,h.2⟩⟩
  simp only [region,free,future,eq]

theorem TrackArc.locality {V : Set Site} {ε K A M b p : ℝ} {Q : ChartPlan V ε K A M b}
    (T : TrackArc Q p) : Reads V T.actual := by
  intro ω ν he
  have eq := region_local (V:=(Q.view Q.first).sites) (W:=(T.mark Q.first).white) ω ν
    (by rwa [Q.sites])
  rw [actual,actual,Mark.body,Mark.body,eq]

local notation "crit" => siteLaw critical

variable {U : ℕ → Set Site} {K p q C c : ℝ}
    (P : ∀ n, ChartPlan (U n) (radius (U n) ^ (-q)) K 3072 (ringBudget p) (ringExponent p))
    (T : ∀ n, TrackArc (P n) p)
    (dom : ∀ n, Domain (U n))
    (ctl : ∀ n, Controlled (P n).toPlan.trace (radius (U n) ^ (-q)) (ringExponent p) C)
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (qp : 0 < q) (bp : 0 < ringExponent p) (kp : 3072 ≤ K) (cp : 0 < C)
    (init : Tendsto (fun n => ((T n).mark (P n).first).angle) atTop (𝓝 c))
include dom ctl large qp bp kp cp init

theorem weak_law {G : Set ℂ → ℝ} {H : ℕ → Set ℂ → ℝ} (g : VariableTest H G) :
    ∃ L : ℝ, Tendsto (fun n => ∫ ω, H n ((T n).actual ω) ∂crit) atTop (𝓝 L) := by
  let fin := fun n => (dom n).1
  let X := fun n => ∫ ω, H n ((T n).actual ω) ∂crit
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε pos
  have h : 0 < ε/12 := by positivity
  obtain ⟨m,δ,e,F,dp,pe,unit,ok⟩ := observation P T dom ctl large qp bp kp cp init g h
  obtain ⟨test,ut,close⟩ := smooth_test pe F unit
  let v := fun n => ∫ s, test (sampleGrid (P n) m δ s) ∂source (Fin m)
  have lim := grid_limit P fin large qp (by norm_num) dp test
  have seq : CauchySeq v := lim.cauchySeq
  obtain ⟨N,limit⟩ := Metric.cauchySeq_iff.mp seq _ h
  have cmp : ∀ᶠ n in atTop, |v n-X n| ≤ 5*(ε/12) := by
    filter_upwards [ok] with n good
    obtain ⟨E,msg,small,safe⟩ := good
    let f := fun ω => H n ((T n).actual ω)
    have mf : Measurable f := finite_local_measurable (fin n)
      (fun ω ν he => congrArg (H n) ((T n).locality ω ν he))
    have range (ω) : f ω ∈ Icc (0:ℝ) 1 := g.unit _ _
    have my : Measurable (sampleGrid (P n) m δ) := measured (P n).toPlan (fin n) _ _
    have near (ω) (out : ω ∉ E) (z) :
        |test (sampleGrid (P n) m δ (ω,z)) - f ω| ≤ ε/12 :=
      close _ _ _ (range ω).1 (safe ω out z)
    exact (test_mean my test ut mf range msg h.le near).trans (by linarith only [small])
  obtain ⟨N₀,good⟩ := eventually_atTop.mp cmp
  refine ⟨max N N₀,?_⟩
  intro n hn k hk
  obtain ⟨n₁,n₂⟩ := max_le_iff.mp hn
  obtain ⟨k₁,k₂⟩ := max_le_iff.mp hk
  have diff := limit n n₁ k k₁
  rw [Real.dist_eq] at diff
  change dist (X n) (X k) < ε
  rw [Real.dist_eq,abs_lt]
  have l := good n n₂
  have r := good k k₂
  constructor <;> linarith only [(abs_lt.mp diff).1,(abs_lt.mp diff).2,
    (abs_le.mp l).1,(abs_le.mp l).2,(abs_le.mp r).1,(abs_le.mp r).2,pos]

#print axioms weak_law

end Shadow

end
end KiwiLean.R404.Triangular.Drive
