import KiwiLean.R404.DriveArcPilot
import KiwiLean.R404.DriveArcFees
import KiwiLean.R404.DriveArcSelector

/-! A finite grid of completed increments reads the actual
restricted component on every retained physical sample. Robustness
holds for all perturbations inside one fixed positive grid radius. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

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

open Polygon

theorem fine_observation {G : Set ℂ → ℝ} {H : ℕ → Set ℂ → ℝ} (g : VariableTest H G) {h : ℝ} (hp : 0 < h) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ m : ℕ in atTop,
    ∃ (e : ℝ) (F : EuclideanSpace ℝ (Fin m) → ℝ), 0 < e ∧ (∀ y, F y ∈ Icc (0:ℝ) 1) ∧
      ∀ᶠ n in atTop, ∃ E : Set Config, MeasurableSet E ∧ (crit).real E < 4*h ∧
        ∀ ω ∉ E, ∀ z : Fin m → ℝ, ∀ y : EuclideanSpace ℝ (Fin m),
          dist y (sampleGrid (P n) m δ (ω,z)) ≤ e →
          |F y - H n ((T n).actual ω)| ≤ h := by
  let fin := fun n => (dom n).1
  have ep (n) : 0 < radius (U n)^(-q) := by
    have pos := ((P n).sound (P n).first).pos
    rw [(P n).sites] at pos
    positivity
  have cp' : 0 ≤ c := ge_of_tendsto' init (fun n => ((T n).mark _).range.1)
  have mp : 0 ≤ ringBudget p := (by norm_num : (0:ℝ) ≤ 6).trans (le_max_left _ _)
  have ap : (0:ℝ) ≤ 3072 := by norm_num
  have lim : Tendsto (fun n => radius (U n)^(-q)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop qp).comp large
  have tiny : Tendsto (fun n => mesh (radius (U n)^(-q))) atTop (𝓝 0) := by
    simpa [mesh] using lim.pow 10
  obtain ⟨B,me,cost,reg⟩ := regular_samples P dom ap mp bp large ep lim hp
  obtain ⟨b,bp',base⟩ := reg.positive
  obtain ⟨L,lt⟩ := exists_nat_gt (-log b)
  have lp : 0 ≤ (L:ℝ) := by positivity
  obtain ⟨N,w,V,wp,unit,approx⟩ := select P reg tiny lp g hp
  obtain ⟨r,rp,rs,rw',sm,ss,price⟩ := width_choice bp wp hp
  let u := r/40
  have up : 0 < u := by unfold u;positivity
  obtain ⟨δ₀,pos₀,calm₀⟩ := modulus (fun n => (P n).toPlan) fin ap ep tiny L up hp
  have positive : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  filter_upwards [positive,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos₀)] with δ dp smallδ
  have calm : ∀ᶠ n in atTop, (crit).real (bad (P n).toPlan L u δ) < h := by
    filter_upwards [calm₀] with n cheap
    apply lt_of_le_of_lt (measureReal_mono ?_) cheap
    rintro ω ⟨x,hx,y,hy,xy,step⟩
    exact ⟨x,hx,y,hy,xy.trans (le_of_lt smallδ),step⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((L:ℝ)/δ))] with m mg
  have wide : L ≤ line δ m := (div_lt_iff₀ dp).mp mg |>.le
  have mp' : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) mg
  let e := u/m
  have eq : m*e ≤ u := by unfold e; field_simp; norm_num
  obtain ⟨d,f,pos,dr,ref⟩ := Shadow.pilot m dp lp rp cp'
  have fit := fee_control P T dom ctl large qp bp kp cp init (L:=L) hp pos dr rp rs rw' sm ss price
  have small : Tendsto (fun n => (m*u/δ)*(2*mesh (radius (U n)^(-q))^2)) atTop (𝓝 0) := by
    simpa using ((tiny.pow 2).const_mul 2).const_mul (m*u/δ)
  let a := fun y : EuclideanSpace ℝ (Fin m) => path u δ y
  let F := fun y => V (moment (a y) (f y) c L r) (a y)
  refine ⟨e,F,by unfold e;positivity,fun y => unit _ _,?_⟩
  filter_upwards [calm,cost,fit,small.eventually_lt_const up,eventually_ge_atTop N]
    with n good fee ok low high
  obtain ⟨E,mE,cheap,safe⟩ := ok
  let D := bad (P n).toPlan L u δ
  refine ⟨B n ∪ E ∪ D,((me n).union mE).union (bad_measurable _ (fin n) L u δ),
    (measureReal_union_le ..).trans_lt ?_,?_⟩
  · have dc : (crit).real D < h := good
    linarith only [dc,cheap,fee,measureReal_union_le (μ:=crit) (B n) E]
  intro ω clear z y near
  have out : ω ∉ B n := fun h => clear (Or.inl (Or.inl h))
  have late : (P n).clock ω (U n).ncard ≤ L := by
    have prior := Real.log_le_log bp' (base n ω out)
    rw [ChartPlan.discount,Real.log_exp] at prior
    linarith only [prior,lt]
  have bound (i) : |y i - sampleGrid (P n) m δ (ω,z) i| ≤ e := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le y _ i).trans near
  have control : (P n).closeDriver ω (a y) L (r/10) := by
    rw [show r/10 = 4*u by unfold u;ring]
    exact close (P n) z dp up.le wide (fun h => clear (Or.inr h)) (y:=y) bound eq low.le
  obtain ⟨i,hi⟩ := safe ω (fun h => clear (Or.inl (Or.inr h))) late
    (a y) (f y) (ref y).1 (ref y).2 control
  exact approx n high ω out _ _ _ i hi

theorem observation {G : Set ℂ → ℝ} {H : ℕ → Set ℂ → ℝ} (g : VariableTest H G) {h : ℝ} (hp : 0 < h) :
    ∃ (m : ℕ) (δ e : ℝ) (F : EuclideanSpace ℝ (Fin m) → ℝ),
      0 < δ ∧ 0 < e ∧ (∀ y, F y ∈ Icc (0:ℝ) 1) ∧
      ∀ᶠ n in atTop, ∃ E : Set Config, MeasurableSet E ∧ (crit).real E < 4*h ∧
        ∀ ω ∉ E, ∀ z : Fin m → ℝ, ∀ y : EuclideanSpace ℝ (Fin m),
          dist y (sampleGrid (P n) m δ (ω,z)) ≤ e →
          |F y - H n ((T n).actual ω)| ≤ h := by
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,dp,alt⟩ := (pos.and (fine_observation P T dom ctl large qp bp kp cp init g hp)).exists
  obtain ⟨m,e,F,p,ok⟩ := alt.exists
  exact ⟨m,δ,e,F,dp,p,ok⟩

#print axioms fine_observation
#print axioms observation

end Shadow

end
end KiwiLean.R404.Triangular.Drive
