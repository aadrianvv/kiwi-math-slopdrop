import KiwiLean.R404.PivotalComparisonWindow

/-! # A four-sided pivotal of positive normalized price

Choose a marked corner and pin three more corners near the other
quarter turns. This works in every sufficiently large physical chart. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem mass_cont {z : Triple} (h : Apart z) : ContinuousAt (mass 1) z := by
  have coord (i : Fin 3) : ContinuousAt (fun y : Triple => y i) z := (continuous_apply i).continuousAt
  have lt {f : Triple → ℝ} (p : 0 < chord (f z)) (c : ContinuousAt f z) :
      ContinuousAt (fun y => logChord (f y)) z := (deriv_logChord p).continuousAt.comp c
  have e := lt (f := fun y => y 0) h.left (coord 0)
  have f := lt (f := fun y => y 1) h.middle (coord 1)
  have g := lt (f := fun y => y 2) h.right (coord 2)
  have a := lt (f := fun y => y 1-y 0) h.first ((coord 1).sub (coord 0))
  have b := lt (f := fun y => y 2-y 1) h.last ((coord 2).sub (coord 1))
  have c := lt (f := fun y => y 2-y 0) h.outer ((coord 2).sub (coord 0))
  have ls : ContinuousAt logMass z := (((((e.add f).add g).add a).add b).add c).div_const 3
  exact ((continuousAt_const (y := (1:ℝ))).mul ls).rexp

theorem regular_apart : Apart Cardy.regular := by
  apply Wide.apart (L := 1) _ le_rfl
  constructor
  · intro i
    simpa only [one_div,inv_one] using regular_central i
  all_goals simp [distEnd,Cardy.regular]; constructor <;> linarith only [two_le_pi]

theorem regular_price (charts : DomainCharts) (cardy : MarkedCardy) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ V : Set Site, Domain V → radius V = R →
      ∃ Q : Quad, MarkedQuad Q ∧ Q.sites = V ∧ c * R^(-(5/4:ℝ)) ≤ price Q := by
  have p := mass_pos 1 Cardy.regular
  have low := (mass_cont regular_apart).eventually (lt_mem_nhds (half_lt_self p))
  obtain ⟨ε,ep,bound⟩ := Metric.eventually_nhds_iff.mp low
  obtain ⟨c,cp,price⟩ := pivotal_lower charts cardy (half_pos p)
  have vanish : Tendsto (fun R : ℝ => tileConstant * R^(-holder)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant
  refine ⟨c,cp,?_⟩
  filter_upwards [price,vanish.eventually_lt_const (half_pos ep),
    vanish.eventually_lt_const (by norm_num : (0:ℝ) < 1/100)] with R le tiny small
  intro V dom eq
  subst R
  obtain ⟨M⟩ := charts _ dom
  let L : Pointed V := ⟨M,1,norm_one⟩
  obtain ⟨s,_,corner,_⟩ := L.corner_near dom 0
  let D := L.repoint s
  have tip : Corner (D.edge 0) := by unfold D; rwa [L.repoint_edge,add_zero]
  have pos := mul_pos tileConstant_pos (rpow_pos_of_pos M.pos (-holder))
  obtain ⟨a,_,tag,_,pins,_⟩ := D.choose_pair dom M.power_mesh pos small.le
  have near := D.pins_near M.power_mesh pos small.le pins regular_central
  have marked : MarkedQuad (D.quad dom a) := ⟨_,dom,D,a,tip,tag,rfl⟩
  refine ⟨_,marked,rfl,le _ marked rfl ?_⟩
  exact (bound (y := a) (by rw [dist_eq_norm];linarith only [near,tiny])).le

#print axioms regular_price
end KiwiLean.R404.Triangular.PivotalAngle
