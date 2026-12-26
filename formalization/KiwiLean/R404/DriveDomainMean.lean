import KiwiLean.R404.DriveSelector

/-! The expectation of any bounded kernel-continuous
test of the actual percolation component converges along arbitrary
sequences of physical domains whose radii tend to infinity. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Polygon
local notation "crit" => siteLaw critical

def domainMean {V : Set Site} {ε K A M b : ℝ} (P : ChartPlan V ε K A M b)
    (G : Set ℂ → ℝ) := ∫ ω, P.valueAt ω G ∂crit

variable {U : ℕ → Set Site} {K A M b q C : ℝ}
    (P : ∀ n, ChartPlan (U n) (radius (U n) ^ (-q)) K A M b)
    (dom : ∀ n, Domain (U n)) (mp : 0 ≤ M)
    (ctl : ∀ n, Controlled (P n).toPlan.trace (radius (U n) ^ (-q)) b C)
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (qp : 0 < q) (bp : 0 < b) (kp : 1 ≤ K) (ap : 0 ≤ A) (ak : A ≤ K) (cp : 0 < C)
include dom mp ctl large qp bp kp ap ak cp

theorem domain_mean {G : Set ℂ → ℝ} (g : DomainTest G) :
    ∃ L : ℝ, Tendsto (fun n => domainMean (P n) G) atTop (𝓝 L) := by
  let fin := fun n => (dom n).1
  have ep (n) : 0 < radius (U n)^(-q) := by
    have pos := ((P n).sound (P n).first).pos
    rw [(P n).sites] at pos
    positivity
  have tiny : Tendsto (fun n => radius (U n)^(-q)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop qp).comp large
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε pos
  have h : 0 < ε/10 := by positivity
  obtain ⟨B,me,cost,reg⟩ := regular_samples P dom ap mp bp large ep tiny h
  obtain ⟨T,u,V,up,unit,approx⟩ := select_value P reg dom tiny large g h
  obtain ⟨m,δ,e,F,a,dp,pe,ok⟩ := signals P fin ctl large qp bp kp ap ak cp T up h
  obtain ⟨test,ut,close⟩ := smooth_test pe (fun y => V (F y) (a y)) (fun y => unit _ _)
  let v := fun n => ∫ p, test (sampleGrid (P n) m δ p) ∂source (Fin m)
  have lim := grid_limit P fin large qp ap dp test
  have seq : CauchySeq v := lim.cauchySeq
  obtain ⟨N,limit⟩ := Metric.cauchySeq_iff.mp seq _ h
  have cmp : ∀ᶠ n in atTop, |v n-domainMean (P n) G| ≤ 3*(ε/10) := by
    filter_upwards [ok,cost,eventually_ge_atTop T] with n good fee big
    obtain ⟨E,msg,small,safe⟩ := good
    let f := fun ω => (P n).valueAt ω G
    have mf : Measurable f := finite_local_measurable (fin n) ((P n).valueAt_local G)
    have range (ω) : f ω ∈ Icc (0:ℝ) 1 :=
      ⟨((P n).valueAt_bounds ω g).1,
        ((P n).valueAt_bounds ω g).2⟩
    have my : Measurable (sampleGrid (P n) m δ) := measured (P n).toPlan (fin n) _ _
    have near (ω) (out : ω ∉ B n ∪ E) (z) :
        |test (sampleGrid (P n) m δ (ω,z)) - f ω| ≤ ε/10 := by
      apply close _ _ _ (range ω).1
      intro y hy
      obtain ⟨d,w⟩ := safe ω (fun x => out (Or.inr x)) z y hy
      exact approx n big ω (fun x => out (Or.inl x)) _ _ d w
    have total := measureReal_union_le (μ:=crit) (B n) E
    exact (test_mean my test ut mf range ((me n).union msg) h.le near).trans
      (by linarith only [total,fee,small])
  obtain ⟨M₀,good⟩ := eventually_atTop.mp cmp
  refine ⟨max N M₀,?_⟩
  intro n hn k hk
  obtain ⟨n₁,n₂⟩ := max_le_iff.mp hn
  obtain ⟨k₁,k₂⟩ := max_le_iff.mp hk
  have diff := limit n n₁ k k₁
  rw [Real.dist_eq] at diff ⊢
  have l := good n n₂
  have r := good k k₂
  apply abs_lt.mpr
  constructor <;> linarith only [(abs_lt.mp diff).1,(abs_lt.mp diff).2,
    (abs_le.mp l).1,(abs_le.mp l).2,(abs_le.mp r).1,(abs_le.mp r).2,pos]

#print axioms domain_mean

end
end KiwiLean.R404.Triangular.Drive
