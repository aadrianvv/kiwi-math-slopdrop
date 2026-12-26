import KiwiLean.R404.Dec26OrdinaryBranchDistribution
import KiwiLean.R404.Dec26OrdinaryBranchClusterLaws

/-! Continuum consequence of literal finite-mesh exploration: conditional on
each positive exterior cell, the *whole* catalogue at every child has the
product of its original laws in those pockets. Hence all joint subsequential
limits are products whenever the child marginals converge. This remains true
when the exterior cells become arbitrarily rare. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set MeasureTheory ProbabilityTheory Filter Function FreshForest
open scoped ENNReal Classical Topology
attribute [local instance] coordMeas coordBorel

abbrev childData := ℕ → ℕ → PointCloud

def onOutside (p:Icc (0:ℝ) 1) (V W F:Set Site) (b:(Set Site → Set Site) → Prop)
    (pos:0<(siteLaw p).real (outsideCell V W F b)) : ProbabilityMeasure Config :=
  ⟨cond (siteLaw p) (outsideCell V W F b),cond_isProbabilityMeasure (by
    intro hz;change 0<((siteLaw p) (outsideCell V W F b)).toReal at pos;simp [hz] at pos)⟩

abbrev childList (n:ℕ)(V F:Set Site)(fin:V.Finite)(x:Site)(d:ℕ→ℝ)(c:ℕ→Bool) : Config→childData :=
  clusterCatalogue n (pocket V F x) (pocketFinite fin F x) d c

structure ForestAt (I:Type*) where
  p : Icc (0:ℝ) 1
  V : Set Site
  W : Set Site
  F : Set Site
  fin : V.Finite
  screen : (Set Site → Set Site) → Prop
  positive : 0<(siteLaw p).real (outsideCell V W F screen)
  x : I→Site
  separate : ∀ i j,i≠j→¬Walk (unseen V F) (x i) (x j)

namespace ForestAt
variable {I:Type*} [Fintype I] (A:ForestAt I)
def oneLaw (n:ℕ)(d:I→ℕ→ℝ)(c:I→ℕ→Bool)(i:I) : ProbabilityMeasure childData :=
  ProbabilityMeasure.map (⟨siteLaw A.p,inferInstance⟩:ProbabilityMeasure Config)
    (childList n A.V A.F A.fin (A.x i) (d i) (c i))

def forestLaw (n:ℕ)(d:I→ℕ→ℝ)(c:I→ℕ→Bool) : ProbabilityMeasure (I→childData) :=
  ProbabilityMeasure.map (onOutside A.p A.V A.W A.F A.screen A.positive)
    (fun w i=>childList n A.V A.F A.fin (A.x i) (d i) (c i) w)

theorem forest_product (n:ℕ)(d:I→ℕ→ℝ)(c:I→ℕ→Bool) :
    A.forestLaw n d c=ProbabilityMeasure.pi (A.oneLaw n d c) := by
  apply Subtype.ext
  exact conditional_branch_distribution A.p A.V A.W A.F A.fin A.screen A.positive A.x A.separate
    (fun i=>childList n A.V A.F A.fin (A.x i) (d i) (c i))
    (fun i _ _ same=>catalogue_local n _ _ _ _ same)
end ForestAt

theorem limit_of_conditional_branches {I:Type*} [Fintype I] (A:ℕ→ForestAt I)
    (d:I→ℕ→ℝ)(c:I→ℕ→Bool)(k:ℕ→ℕ)(Q:I→ProbabilityMeasure childData)
    (lim:∀ i,Tendsto (fun m=>(A (k m)).oneLaw (k m) d c i) atTop (𝓝 (Q i))) :
    Tendsto (fun m=>(A (k m)).forestLaw (k m) d c) atTop (𝓝 (ProbabilityMeasure.pi Q)) := by
  simp_rw [ForestAt.forest_product]
  exact ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr lim)

#print axioms ForestAt.forest_product
#print axioms limit_of_conditional_branches
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
