import KiwiLean.R404.DriveSignals
import KiwiLean.R404.DriveTestMean
import KiwiLean.R404.DriveGridLaw

/-! Universal convergence criterion for joint tests of the
terminal discount and the entire stopped signal. Tests may use
arbitrarily long compact horizons as the tolerance decreases. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Polygon
local notation "crit" => siteLaw critical

structure SignalTest (G : ℝ → (ℝ → ℝ) → ℝ) : Prop where
  unit : ∀ x a, G x a ∈ Icc (0:ℝ) 1
  modulus : ∀ η : ℝ, 0 < η → ∃ (T : ℕ) (h : ℝ), 0 < h ∧
    ∀ x y a b, |x-y| ≤ h → (∀ t ∈ Icc (0:ℝ) T, |a t-b t| ≤ h) → |G x a-G y b| ≤ η

def signalMean {V : Set Site} {ε K A M b : ℝ} (P : ChartPlan V ε K A M b)
    (G : ℝ → (ℝ → ℝ) → ℝ) :=
  ∫ ω, G (P.discount ω) (P.stopped ω) ∂crit

variable {U : ℕ → Set Site} {K A M b q C : ℝ}
    (P : ∀ n, ChartPlan (U n) (radius (U n) ^ (-q)) K A M b)
    (fin : ∀ n, (U n).Finite)
    (ctl : ∀ n, Controlled (P n).toPlan.trace (radius (U n) ^ (-q)) b C)
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (qp : 0 < q) (bp : 0 < b) (kp : 1 ≤ K) (ap : 0 ≤ A) (ak : A ≤ K) (cp : 0 < C)
include fin ctl large qp bp kp ap ak cp

theorem weak_signal {G : ℝ → (ℝ → ℝ) → ℝ} (test : SignalTest G) :
    ∃ L : ℝ, Tendsto (fun n => signalMean (P n) G) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  have pos : 0 < ε/8 := by positivity
  obtain ⟨T,h,hp,modulus⟩ := test.modulus _ pos
  obtain ⟨m,δ,e,F,a,dp,pe,ok⟩ := signals P fin ctl large qp bp kp ap ak cp T hp pos
  obtain ⟨g,unit,close⟩ := smooth_test pe (fun y => G (F y) (a y)) (fun y => test.unit _ _)
  let v := fun n => ∫ p, g (sampleGrid (P n) m δ p) ∂source (Fin m)
  have lim := grid_limit P fin large qp ap dp g
  have seq : CauchySeq v := lim.cauchySeq
  obtain ⟨N,limit⟩ := Metric.cauchySeq_iff.mp seq _ pos
  obtain ⟨M₀,good⟩ := eventually_atTop.mp ok
  have approx (n) (hn : M₀ ≤ n) : |v n-signalMean (P n) G| ≤ ε/4 := by
    obtain ⟨E,me,small,safe⟩ := good n hn
    let f := fun ω => G ((P n).discount ω) ((P n).stopped ω)
    have mf : Measurable f := finite_local_measurable (fin n) fun ω ν he => by
      obtain ⟨x,y⟩ := (P n).signal_local ω he
      unfold f
      rw [x,y]
    have my : Measurable (sampleGrid (P n) m δ) := measured (P n).toPlan (fin n) _ _
    have near (ω) (out : ω ∉ E) (z) :
        |g (sampleGrid (P n) m δ (ω,z)) - f ω| ≤ ε/8 := by
      apply close _ _ _ (test.unit _ _).1
      intro y hy
      obtain ⟨u,w⟩ := safe ω out z y hy
      exact modulus _ _ _ _ u w
    exact (test_mean my g unit mf (fun _ => test.unit _ _) me pos.le near).trans
      (by linarith only [small])
  refine ⟨max N M₀,?_⟩
  intro n hn k hk
  obtain ⟨n₁,n₂⟩ := max_le_iff.mp hn
  obtain ⟨k₁,k₂⟩ := max_le_iff.mp hk
  have diff := limit n n₁ k k₁
  rw [Real.dist_eq] at diff ⊢
  have l := approx n n₂
  have r := approx k k₂
  apply abs_lt.mpr
  constructor <;> linarith only [(abs_lt.mp diff).1,(abs_lt.mp diff).2,
    (abs_le.mp l).1,(abs_le.mp l).2,(abs_le.mp r).1,(abs_le.mp r).2,ep]

#print axioms weak_signal

end
end KiwiLean.R404.Triangular.Drive
