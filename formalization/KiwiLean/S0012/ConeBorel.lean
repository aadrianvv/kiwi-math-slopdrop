import KiwiLean.S0012.TreeBoundary
import Mathlib.MeasureTheory.PiSystem

/-! Prefix cones form a countable generating π-system for the *actual*
LPP Borel space. Consequently cylinder measurability suffices to make a
probability flow a Borel rule on all Borel events. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

abbrev coneFamily : Set (Set BoundaryRay) := Set.range addressCone

theorem isOpen_addressCone (v : Address) : IsOpen (addressCone v) := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  refine ⟨Real.exp (-(v.length : ℝ)),Real.exp_pos _,?_⟩
  rw [addressCone_eq_cylinder hx,rayCylinder_closedBall]
  exact Metric.ball_subset_closedBall

theorem prefix_at_ray (x : BoundaryRay) (n : ℕ) : addressCone (rayPrefix x.seq n)=rayCylinder x n := by
  have h : x∈addressCone (rayPrefix x.seq n) := by simp [addressCone]
  simpa only [prefix_length] using addressCone_eq_cylinder h

theorem cone_basis : IsTopologicalBasis coneFamily := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro u ⟨v,rfl⟩; exact isOpen_addressCone v
  · intro x U hx hU
    obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hU x hx
    have ht : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hr)).exists
    refine ⟨addressCone (rayPrefix x.seq n),⟨_,rfl⟩,by simp [addressCone],?_⟩
    rw [prefix_at_ray,rayCylinder_closedBall]
    exact (Metric.closedBall_subset_ball hn).trans hB

instance : SecondCountableTopology BoundaryRay := cone_basis.secondCountableTopology (Set.countable_range _)

theorem cone_generate : (inferInstance : MeasurableSpace BoundaryRay)=MeasurableSpace.generateFrom coneFamily :=
  cone_basis.borel_eq_generateFrom

theorem cone_pi : IsPiSystem coneFamily := by
  rintro a ⟨u,rfl⟩ b ⟨v,rfl⟩ ⟨x,hx,hy⟩
  rcases le_total u.length v.length with h|h
  · refine ⟨v,?_⟩; apply Eq.symm; apply Set.inter_eq_right.mpr
    rw [addressCone_eq_cylinder hx,addressCone_eq_cylinder hy]
    exact fun y hh i hi => hh i (hi.trans_le h)
  · refine ⟨u,?_⟩; apply Eq.symm; apply Set.inter_eq_left.mpr
    rw [addressCone_eq_cylinder hx,addressCone_eq_cylinder hy]
    exact fun y hh i hi => hh i (hi.trans_le h)

/-- A cylinderwise Borel family of probability measures is Borel on every
Borel boundary event, with no stationarity or compactness requirement. -/
theorem measurable_flow_of_cones {X : Type*} [MeasurableSpace X] (M : X → Measure BoundaryRay)
    [∀ x, IsProbabilityMeasure (M x)] (hc : ∀ v, Measurable (fun x => M x (addressCone v)))
    {B : Set BoundaryRay} (hB : MeasurableSet B) : Measurable (fun x => M x B) := by
  induction B, hB using MeasurableSpace.induction_on_inter cone_generate cone_pi with
  | empty => simp
  | basic s hs => obtain ⟨v,rfl⟩:=hs; exact hc v
  | compl s hs ih =>
    have hh : Measurable (fun x : X => (1:ℝ≥0∞)-M x s) := by
      have he : (fun x : X => (1:ℝ≥0∞)-M x s) = (fun _ : X => (1:ℝ≥0∞))-(fun x => M x s) := rfl
      rw [he]; exact (measurable_const (a:=(1:ℝ≥0∞))).sub ih
    simpa only [prob_compl_eq_one_sub hs] using hh
  | iUnion f hd hm ih => simpa only [measure_iUnion hd hm] using Measurable.tsum ih

theorem measure_ext_cones (M N : Measure BoundaryRay) [IsProbabilityMeasure M] [IsProbabilityMeasure N]
    (h : ∀ v, M (addressCone v)=N (addressCone v)) : M=N := by
  apply Measure.ext; intro B hB
  induction B, hB using MeasurableSpace.induction_on_inter cone_generate cone_pi with
  | empty => simp
  | basic s hs => obtain ⟨v,rfl⟩:=hs; exact h v
  | compl s hs ih => rw [prob_compl_eq_one_sub hs,prob_compl_eq_one_sub hs,ih]
  | iUnion f hd hm ih => simp only [measure_iUnion hd hm,ih]

#print axioms measurable_flow_of_cones
#print axioms measure_ext_cones
end
end KiwiLean.S0012
