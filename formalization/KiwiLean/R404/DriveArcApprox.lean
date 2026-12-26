import KiwiLean.R404.DriveTestMean
import KiwiLean.R404.DriveGridLaw

/-! Observables approximable on all sufficiently fine common grids.
Pointwise multiplication preserves this property, allowing arbitrary
finite joint tests without independent copies of the driving process. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric BoundedContinuousFunction
namespace Shadow
open Polygon
local notation "crit" => siteLaw critical

variable {U : ℕ → Set Site} {K A M b q : ℝ}
    {P : ∀ n, ChartPlan (U n) (radius (U n) ^ (-q)) K A M b}
    {X Y : ℕ → Config → ℝ}

structure Readable (P : ∀ n, ChartPlan (U n) (radius (U n) ^ (-q)) K A M b)
    (X : ℕ → Config → ℝ) : Prop where
  measured : ∀ n, Measurable (X n)
  unit : ∀ n ω, X n ω ∈ Icc (0:ℝ) 1
  approx : ∀ h : ℝ, 0 < h → ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ m : ℕ in atTop,
    ∃ g : EuclideanSpace ℝ (Fin m) →ᵇ ℝ, (∀ y, g y ∈ Icc (0:ℝ) 1) ∧
    ∀ᶠ n in atTop, ∃ E : Set Config, MeasurableSet E ∧ (crit).real E ≤ h ∧
      ∀ ω ∉ E, ∀ z : Fin m → ℝ, |g (sampleGrid (P n) m δ (ω,z)) - X n ω| ≤ h

namespace Readable

theorem one (P : ∀ n, ChartPlan (U n) (radius (U n) ^ (-q)) K A M b) :
    Readable P (fun _ _ => 1) := by
  refine ⟨fun _ => measurable_const,fun _ _ => ⟨zero_le_one,le_rfl⟩,?_⟩
  intro h hp
  exact .of_forall fun _ => .of_forall fun _ =>
    ⟨1,by simp,.of_forall fun _ => ⟨∅,MeasurableSet.empty,by simp [hp.le],by simp [hp.le]⟩⟩

theorem mul (x : Readable P X) (y : Readable P Y) :
    Readable P (fun n ω => X n ω * Y n ω) := by
  have prod {r s : ℝ} (u : r ∈ Icc (0:ℝ) 1) (v : s ∈ Icc (0:ℝ) 1) :
      r*s ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg u.1 v.1,(mul_le_of_le_one_left v.1 u.2).trans v.2⟩
  refine ⟨fun n => (x.measured n).mul (y.measured n),
    fun n ω => prod (x.unit n ω) (y.unit n ω),?_⟩
  intro h hp
  filter_upwards [x.approx _ (half_pos hp),y.approx _ (half_pos hp)] with δ a c
  filter_upwards [a,c] with m r s
  obtain ⟨f,u,first⟩ := r
  obtain ⟨g,v,last⟩ := s
  refine ⟨f*g,fun w => prod (u w) (v w),?_⟩
  filter_upwards [first,last] with n i j
  obtain ⟨B,mb,cb,sb⟩ := i
  obtain ⟨D,md,cd,sd⟩ := j
  refine ⟨B ∪ D,mb.union md,(measureReal_union_le ..).trans ?_,?_⟩
  · linarith only [cb,cd]
  intro ω clear z
  let w := sampleGrid (P n) m δ (ω,z)
  change |f w*g w-X n ω*Y n ω| ≤ h
  rw [show f w*g w-X n ω*Y n ω =
    f w*(g w-Y n ω)+(f w-X n ω)*Y n ω by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (u w).1,abs_of_nonneg (y.unit n ω).1]
  have low := (mul_le_of_le_one_left (abs_nonneg _) (u w).2).trans
    (sd ω (fun m => clear (Or.inr m)) z)
  have high := (mul_le_of_le_one_right (abs_nonneg _) (y.unit n ω).2).trans
    (sb ω (fun m => clear (Or.inl m)) z)
  exact (add_le_add low high).trans_eq (add_halves h)

theorem product {ι : Type} (s : Finset ι) {Z : ι → ℕ → Config → ℝ}
    (good : ∀ i, Readable P (Z i)) :
    Readable P (fun n ω => ∏ i ∈ s, Z i n ω) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using one P
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (good i).mul ih

theorem limit (x : Readable P X) (fin : ∀ n, (U n).Finite)
    (large : Tendsto (fun n => radius (U n)) atTop atTop) (qp : 0 < q) (ap : 0 ≤ A) :
    ∃ L, Tendsto (fun n => ∫ ω, X n ω ∂crit) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε pos
  have hp : 0 < ε/6 := by positivity
  have posδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,dp,est⟩ := (posδ.and (x.approx _ hp)).exists
  obtain ⟨m,g,unit,ok⟩ := est.exists
  let v := fun n => ∫ s, g (sampleGrid (P n) m δ s) ∂source (Fin m)
  have seq : CauchySeq v := (grid_limit P fin large qp ap dp g).cauchySeq
  obtain ⟨N,limit⟩ := Metric.cauchySeq_iff.mp seq _ hp
  have cmp : ∀ᶠ n in atTop, |v n - ∫ ω, X n ω ∂crit| ≤ ε/3 := by
    filter_upwards [ok] with n good
    obtain ⟨E,msg,small,safe⟩ := good
    have my : Measurable (sampleGrid (P n) m δ) := Drive.measured (P n).toPlan (fin n) _ _
    exact (test_mean my g unit (x.measured n) (x.unit n) msg hp.le safe).trans
      (by linarith only [small])
  obtain ⟨N₀,good⟩ := eventually_atTop.mp cmp
  refine ⟨max N N₀,?_⟩
  intro n hn k hk
  obtain ⟨n₁,n₂⟩ := max_le_iff.mp hn
  obtain ⟨k₁,k₂⟩ := max_le_iff.mp hk
  have diff := limit n n₁ k k₁
  rw [Real.dist_eq] at diff
  rw [Real.dist_eq,abs_lt]
  obtain ⟨l,r⟩ := abs_le.mp (good n n₂)
  obtain ⟨a,b⟩ := abs_le.mp (good k k₂)
  constructor <;> linarith only [(abs_lt.mp diff).1,(abs_lt.mp diff).2,l,r,a,b,pos]

#print axioms product
#print axioms limit
end Readable

end Shadow

end
end KiwiLean.R404.Triangular.Drive
