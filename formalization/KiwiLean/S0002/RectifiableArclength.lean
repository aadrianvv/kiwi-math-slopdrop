import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! The exact monotone arclength factor of every continuous rectifiable
metric-space curve.  It simultaneously preserves variation after *any*
pointwise map into any other metric, for example induced Minkowski distance.
No differentiability or embedded-geodesic regularity of the input is assumed. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Set
open scoped ENNReal
variable {E : Type*} [MetricSpace E]

abbrev clock (f : ℝ→E) (a b : ℝ) (t : ℝ) := variationOnFromTo f (Icc a b) a t

theorem dist_le_clock {a b : ℝ} (hab : a≤b) {f : ℝ→E} (hf : BoundedVariationOn f (Icc a b))
    {x y : ℝ} (hx : x∈Icc a b) (hy : y∈Icc a b) : dist (f x) (f y) ≤ dist (clock f a b x) (clock f a b y) := by
  have A : a∈Icc a b := left_mem_Icc.mpr hab
  have H := hf.locallyBoundedVariationOn
  have M := variationOnFromTo.monotoneOn H A
  have inc {x y : ℝ} (hx : x∈Icc a b) (hy : y∈Icc a b) (hxy : x≤y) :
      dist (f x) (f y) ≤ clock f a b y-clock f a b x := by
    rw [clock,clock,variationOnFromTo.sub_right H A hy hx,variationOnFromTo.eq_of_le _ _ hxy]
    exact (hf.mono inter_subset_left).dist_le ⟨hx,⟨le_rfl,hxy⟩⟩ ⟨hy,⟨hxy,le_rfl⟩⟩
  rcases le_total x y with h|h
  · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (M hx hy h)),neg_sub]
    exact inc hx hy h
  · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (M hy hx h)),dist_comm]
    exact inc hy hx h

/-- The factor on `Icc 0 L` is a genuine unit-Lipschitz parametrization,
and its total variation is *exactly* L, including zero-length inputs. -/
structure Factor (f : ℝ→E) (a b : ℝ) where
  curve : ℝ→E
  image : clock f a b '' Icc a b = Icc 0 (clock f a b b)
  monotone : MonotoneOn (clock f a b) (Icc a b)
  factor : EqOn (curve ∘ clock f a b) f (Icc a b)
  lip : LipschitzOnWith 1 curve (Icc 0 (clock f a b b))
  variation : eVariationOn curve (Icc 0 (clock f a b b))=ENNReal.ofReal (clock f a b b)

theorem exists_factor {a b : ℝ} (hab : a≤b) (f : ℝ→E) (fc : ContinuousOn f (Icc a b))
    (fb : BoundedVariationOn f (Icc a b)) : Nonempty (Factor f a b) := by
  let s := Icc a b
  let c := clock f a b
  let d := Icc 0 (c b)
  have A : a∈s := left_mem_Icc.mpr hab
  have c0 : c a=0 := variationOnFromTo.self ..
  have cm : MonotoneOn c s := variationOnFromTo.monotoneOn fb.locallyBoundedVariationOn A
  have cc : ContinuousOn c s := fun x hx ↦ (fb.continuousWithinAt_variationOnFromTo_iff A hx).2 (fc x hx)
  have im : c '' s=d := by rw [cc.image_Icc_of_monotoneOn hab cm,c0]
  let ψ := Function.invFunOn c s
  have right : RightInvOn ψ c d := by rw [←im]; exact (surjOn_image c s).rightInvOn_invFunOn
  have ψs : MapsTo ψ d s := by rw [←im];exact (surjOn_image c s).mapsTo_invFunOn
  let v := f∘ψ
  have vfact : EqOn (v∘c) f s := by
    intro x hx
    have B : c x∈d := by rw [←im];exact mem_image_of_mem c hx
    have H := dist_le_clock hab fb (ψs B) hx
    change dist (f (ψ (c x))) (f x) ≤ dist (c (ψ (c x))) (c x) at H
    rw [right B,dist_self] at H
    exact dist_le_zero.mp H
  have L : LipschitzOnWith 1 v d := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    have H := dist_le_clock hab fb (ψs hx) (ψs hy)
    change dist (v x) (v y) ≤ dist (c (ψ x)) (c (ψ y)) at H
    rw [right hx,right hy] at H; simpa using H
  refine ⟨⟨v,im,cm,vfact,L,?_⟩⟩
  have K : eVariationOn v d=eVariationOn f s := by
    rw [←im,← eVariationOn.comp_eq_of_monotoneOn v c cm,eVariationOn.congr vfact]
  change eVariationOn v d=_
  rw [K,clock,variationOnFromTo.eq_of_le _ _ hab,inter_self,ENNReal.ofReal_toReal fb]

/-- In particular, changing to the induced norm on the image does not
alter the correctness of the round-arclength parametrization. -/
theorem Factor.all_image_lengths {a b : ℝ} {f : ℝ→E} (z : Factor f a b)
    {Y : Type*} [PseudoEMetricSpace Y] (P : E→Y) :
    eVariationOn (P∘f) (Icc a b)=eVariationOn (P∘z.curve) (Icc 0 (clock f a b b)) := by
  rw [←z.image,←eVariationOn.comp_eq_of_monotoneOn (P∘z.curve) (clock f a b) z.monotone]
  exact eVariationOn.congr (z.factor.comp_left).symm

#print axioms exists_factor
#print axioms Factor.all_image_lengths
end
end KiwiLean.S0002.Arclength
