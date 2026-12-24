import KiwiLean.Wave3_7Host

/-! A tall centrally symmetric integral host retaining each lower-chain
corner and its mirror. The displacement is purely vertical in the planar
factor, so each reflected point lies inside every original lower chart. -/
namespace KiwiLean.Wave3_7
open Set
noncomputable section

variable {J : Type*}

def LatticeLinearEquiv.centralNeg (J : Type*) : LatticeLinearEquiv J where
  integer := LinearEquiv.neg ℤ
  rational := LinearEquiv.neg ℚ
  real := LinearEquiv.neg ℝ
  int_cast := fun z ↦ by funext j; simp [castPoint]
  rat_cast := fun z ↦ by funext j; simp [rationalPoint]

def centralReflect (v : J → ℤ) := (LatticeLinearEquiv.centralNeg J).place v

theorem centralReflect_apply (v : J → ℤ) (x : J → ℝ) :
    centralReflect v x = castPoint v - x := by
  rw [centralReflect,LatticeLinearEquiv.place_apply,sub_eq_add_neg]
  rfl

theorem centralReflect_involutive (v : J → ℤ) : Function.Involutive (centralReflect v) := by
  intro x
  rw [centralReflect_apply,centralReflect_apply]
  abel

def LatticeLinearEquiv.opposite (L : LatticeLinearEquiv J) : LatticeLinearEquiv J where
  integer := (LinearEquiv.neg ℤ).trans L.integer
  rational := (LinearEquiv.neg ℚ).trans L.rational
  real := (LinearEquiv.neg ℝ).trans L.real
  int_cast := by
    intro z
    have hc : -(castPoint z) = castPoint (-z) := by funext j; simp [castPoint]
    change L.real (-(castPoint z)) = castPoint (L.integer (-z))
    rw [hc,L.int_cast]
  rat_cast := by
    intro z
    have hc : -(rationalPoint z) = rationalPoint (-z) := by funext j; simp [rationalPoint]
    change L.real (-(rationalPoint z)) = rationalPoint (L.rational (-z))
    rw [hc,L.rat_cast]

theorem opposite_chart_place (L : LatticeLinearEquiv J) (v t : J → ℤ) (x : J → ℝ) :
    L.opposite.place (v-t) x = centralReflect v (L.place t x) := by
  rw [centralReflect_apply,LatticeLinearEquiv.place_apply,LatticeLinearEquiv.place_apply]
  have hc : castPoint (v-t) = castPoint v - castPoint t := by funext j; simp [castPoint]
  have he : L.opposite.real.symm x = -L.real.symm x := rfl
  rw [hc,he]
  abel

def hullWithReflection (v : J → ℤ) (P : Set (J → ℝ)) :=
  convexHull ℝ (P ∪ centralReflect v '' P)

theorem hullWithReflection_invariance (v : J → ℤ) (P : Set (J → ℝ)) :
    centralReflect v '' hullWithReflection v P = hullWithReflection v P := by
  change (centralReflect v).toAffineMap '' convexHull ℝ _ = _
  rw [AffineMap.image_convexHull,image_union,image_image]
  change convexHull ℝ (centralReflect v '' P ∪ ((centralReflect v) ∘ (centralReflect v)) '' P) = _
  have hii : ((centralReflect v) ∘ (centralReflect v)) = id :=
    funext (centralReflect_involutive v)
  rw [hii,image_id,union_comm]
  rfl

theorem hullWithReflection_integral (v : J → ℤ) {P : Set (J → ℝ)} (hP : IsIntegralPolytope P) :
    IsIntegralPolytope (hullWithReflection v P) :=
  hP.hull_union ((LatticeLinearEquiv.centralNeg J).place_integral v hP)

/-- Twice the reflection center. Even T makes all its coordinates even. -/
def tallMirror (d N T : ℕ) : HostAxis d → ℤ :=
  Sum.elim (fun i ↦ if i = 0 then 0 else 2*((T:ℤ)*(N+3)^2+1)) (fun _ ↦ (T:ℤ))

theorem tallMirror_y (d N T : ℕ) :
    castPoint (tallMirror d N T) (.inl 1) = 2*((T:ℝ)*(N+3)^2+1) := by
  simp [tallMirror,castPoint]

theorem lowerChain_reflection_disjoint (d N T : ℕ) :
    Disjoint (lowerChainHost d N T) (centralReflect (tallMirror d N T) '' lowerChainHost d N T) := by
  refine disjoint_left.mpr ?_
  rintro _ hy ⟨x,hx,rfl⟩
  have hxY := (lowerChainHost_xy_bounds d N T hx).2
  have hyY := (lowerChainHost_xy_bounds d N T hy).2
  rw [centralReflect_apply,Pi.sub_apply,tallMirror_y] at hyY
  linarith

theorem lowerChain_symmetric_cover (d N T j : ℕ) (hj : 0 < j) :
    hullWithReflection (tallMirror d N T) (lowerChainHost d N T) ⊆
      lowerChainPlace d T j '' closedOrthant (HostAxis d) := by
  have hcv : Convex ℝ (closedOrthant (HostAxis d)) := by
    intro x hx y hy a b ha hb _ i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  apply convexHull_min _ (hcv.affine_image (lowerChainPlace d T j).toAffineMap)
  refine union_subset (lowerChainHost_in_orthant d N T j) ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨hx0,hx1⟩ := lowerChainHost_xy_bounds d N T hx
  apply lowerChain_upper_left_in_orthant d N T j hj
  · rw [centralReflect_apply,Pi.sub_apply]
    have h0 : castPoint (tallMirror d N T) (.inl 0) = 0 := by simp [tallMirror,castPoint]
    rw [h0]
    linarith
  · rw [centralReflect_apply,Pi.sub_apply,tallMirror_y]
    have h0 : (0:ℝ) ≤ (T:ℝ)*(N+3)^2 := by positivity
    linarith
  · intro i
    rw [centralReflect_apply,Pi.sub_apply]
    change 0 ≤ (T:ℝ)-x (.inr i)
    exact sub_nonneg.mpr (hx.2 i).2

#print axioms lowerChain_symmetric_cover
#print axioms hullWithReflection_invariance
end
end KiwiLean.Wave3_7
