import KiwiLean.R404.DriveArcObservation
import KiwiLean.R404.DriveArcApprox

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

theorem readable {G : Set ℂ → ℝ} {H : ℕ → Set ℂ → ℝ} (g : VariableTest H G) :
    Readable P (fun n ω => H n ((T n).actual ω)) := by
  refine ⟨fun n => finite_local_measurable (dom n).1
    (fun ω ν he => congrArg (H n) ((T n).locality ω ν he)),
    fun n _ => g.unit n _,?_⟩
  intro h hp
  have p : 0 < h/4 := by positivity
  filter_upwards [fine_observation P T dom ctl large qp bp kp cp init g p] with δ fine
  filter_upwards [fine] with m ok
  obtain ⟨e,F,pe,unit,est⟩ := ok
  obtain ⟨test,ut,close⟩ := smooth_test pe F unit
  refine ⟨test,ut,?_⟩
  filter_upwards [est] with n good
  obtain ⟨E,msg,small,safe⟩ := good
  refine ⟨E,msg,by linarith only [small],?_⟩
  intro ω clear z
  exact (close _ _ _ (g.unit _ _).1 (safe ω clear z)).trans (by linarith)

theorem weak_law {G : Set ℂ → ℝ} {H : ℕ → Set ℂ → ℝ} (g : VariableTest H G) :
    ∃ L : ℝ, Tendsto (fun n => ∫ ω, H n ((T n).actual ω) ∂crit) atTop (𝓝 L) :=
  (readable P T dom ctl large qp bp kp cp init g).limit
    (fun n => (dom n).1) large qp (by norm_num)

#print axioms readable
#print axioms weak_law

end Shadow

end
end KiwiLean.R404.Triangular.Drive
