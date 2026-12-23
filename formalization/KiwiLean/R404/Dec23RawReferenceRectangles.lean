import KiwiLean.R404.Dec23FourBoxWindowExtension
import KiwiLean.R404.Dec23ReferenceInputs
/-! Characteristic rectangles from the raw physical four-arm window and
two true exponential crossing laws, without a spatial scaling limit. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm
/-- Only exponential decay of the actual subcritical open rectangles or
supercritical blocking closed rectangles, outside the correlation scale.
No cluster event or one-arm estimate is included. -/
def OffCriticalCrossingDecay : Prop :=
  ∃B c:ℝ,0≤B ∧ 0<c ∧ ∀p:Icc (0:ℝ) 1,(p:ℝ)≠1/2→
    (∀ s:ℕ,0<s→(siteLaw p).real (openHorizontalCrossing s)≤B*Real.exp (-(c*((s:ℝ)/referenceRadius p)))) ∨
    (∀ s:ℕ,0<s→(siteLaw p).real (wideClosedCrossing s)≤B*Real.exp (-(c*((s:ℝ)/referenceRadius p))))

theorem JointFisherGeometry.all_reference_arms {a q k U:ℝ} (G:JointFisherGeometry 1 1 a q k U):
    ∃A:ℝ,0≤A ∧ ∀p:Icc (0:ℝ) 1,∀L:ℕ,0<L→((p:ℝ)=1/2 ∨ (L:ℝ)≤referenceRadius p)→
      (siteLaw p).real (fullPlaneArm 0 L)≤A*(L:ℝ)^(-armExponent):=by
  obtain ⟨r,H⟩:=eventually_atTop.mp G.laws
  let r₀:=max 1 r
  let A:=max U (r₀^armExponent)
  have rp:0<r₀:=zero_lt_one.trans_le (le_max_left _ _)
  have ae:0≤armExponent:=by norm_num [armExponent]
  have fromR (p:Icc (0:ℝ) 1) (L:ℕ) (lp:0<L) (R:ℝ) (rR:r≤R) (Rpos:0<R) (lr:(L:ℝ)≤R)
      (near:|(p:ℝ)-(critical:ℝ)|≤1*R^(-(3/4:ℝ))): (siteLaw p).real (fullPlaneArm 0 L)≤A*(L:ℝ)^(-armExponent):=by
    exact (((H R rR p near).2.2 0 L lp (by simpa only [one_mul] using lr)).2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine ⟨A,G.upper_pos.le.trans (le_max_left _ _),?_⟩
  intro p L lp cases
  rcases cases with crit|sz
  · let R:=max r₀ (L:ℝ)
    apply fromR p L lp R ((le_max_right _ _).trans (le_max_left _ _)) (rp.trans_le (le_max_left _ _)) (le_max_right _ _)
    rw [show (critical:ℝ)=1/2 from rfl,crit,sub_self,abs_zero]
    positivity
  · let T:=referenceRadius p
    by_cases large:r₀≤T
    · have Tp:0<T:=rp.trans_le large
      apply fromR p L lp T ((le_max_right _ _).trans large) Tp sz
      unfold T referenceRadius
      rw [←Real.rpow_mul (abs_nonneg _),show (-(4/3:ℝ))*(-(3/4:ℝ))=1 by norm_num,Real.rpow_one,one_mul]
    have lpos:0<(L:ℝ):=by exact_mod_cast lp
    have bound: (L:ℝ)^armExponent≤A:=(Real.rpow_le_rpow lpos.le (sz.trans (le_of_not_ge large)) ae).trans (le_max_right _ _)
    refine (show (siteLaw p).real (fullPlaneArm 0 L)≤1 from measureReal_le_one).trans ?_
    rw [Real.rpow_neg lpos.le,←div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos lpos _)]
    exact bound

theorem reference_rectangles_from_limit_and_crossings {c K:ℝ} (hc:0<c) (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (envelope:∃M D:ℝ,Pivotal.CriticalEnvelope M D)
    (K1:1≤K) (raw:UniformFourBoxWindow 1 K) (tails:OffCriticalCrossingDecay):ReferenceRectangleInputs:=by
  obtain ⟨a,q,k,U,G⟩:=joint_geometry_from_disk_limit_and_four hc lim envelope (show (0:ℝ)≤1 by norm_num) K1 (show (0:ℝ)<1 by norm_num) raw
  obtain ⟨A,A0,arms⟩:=G.all_reference_arms
  obtain ⟨B,h,B0,hp,decay⟩:=tails
  refine ⟨A,B,h,A0,B0,hp,?_⟩
  intro p pc
  rcases decay p pc with left|right
  · exact Or.inl ⟨fun L pos bound=>arms p L pos (Or.inr bound),left⟩
  exact Or.inr ⟨fun L pos bound=>arms p L pos (Or.inr bound),right⟩

theorem reference_rectangles_of_four_and_crossings {c η K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (K1:1≤K) (raw:UniformFourBoxWindow 1 K) (tails:OffCriticalCrossingDecay):ReferenceRectangleInputs:=
  reference_rectangles_from_limit_and_crossings hc (disk.limit hη) (criticalEnvelope_of_disk hc hη disk) K1 raw tails

#print axioms JointFisherGeometry.all_reference_arms
#print axioms reference_rectangles_of_four_and_crossings
end KiwiLean.R404.Triangular
end
