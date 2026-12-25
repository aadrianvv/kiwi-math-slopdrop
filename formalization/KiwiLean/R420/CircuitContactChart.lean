module

public import KiwiLean.R420.CircuitActiveVariables

/-! # The angular frame on the genuine, reindexed inequalities

Drop the inactive inequalities and divide every remaining coordinate
by its own positive slack. This does not change the dimension of the
angular row space, its boundedness/centeredness, or its proper faces.
The statement applies to a whole chamber as well as a wall vertex figure.
-/
public section
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module
set_option autoImplicit false
variable {V W : Type*} [Fintype V] [Fintype W] {H : Submodule ℝ (V→ℝ)} {t : V→ℝ}

@[expose] def contactMap (H : Submodule ℝ (V→ℝ)) (f : W→V) (t : V→ℝ) : H →ₗ[ℝ] (W→ℝ) where
  toFun x w := x.val (f w)/t (f w)
  map_add' x y := by funext w; exact add_div _ _ _
  map_smul' c x := by funext w; change c*x.val (f w)/t (f w) = c*(x.val (f w)/t (f w)); ring

variable (f : W→V) (live : ∀j,j∈Set.range f ↔ Contact H t j)
    (positive : ∀j,0<t j) (center : ∀x : H,(∀j,x.val j≤0) → x=0)
local notation "Φ" => contactMap H f t
local notation "K" => LinearMap.range Φ

include live positive center
omit [Fintype W] in
theorem contactMap_injective : Function.Injective Φ := by
  intro x y eq
  apply contact_determine positive center
  intro j hj
  obtain ⟨w,rfl⟩ := (live j).mpr hj
  have e := congrFun eq w
  exact (div_left_inj' (positive _).ne').mp e

omit [Fintype W] in
theorem contactMap_rank : finrank ℝ K=finrank ℝ H :=
  LinearMap.finrank_range_of_inj (contactMap_injective f live positive center)

omit [Fintype W] in
theorem contactMap_center : ∀x : K,(∀j,x.val j≤0) → x=0 := by
  rintro ⟨_,⟨y,rfl⟩⟩ sign
  have z := centered_by_contact positive center y (fun j hj => by
    obtain ⟨w,rfl⟩ := (live j).mpr hj
    exact le_of_not_gt (fun h => (div_pos h (positive _)).not_ge (sign w)))
  exact Subtype.ext (z ▸ map_zero (contactMap H f t))

theorem contactMap_faces [Nonempty W] (inj : Function.Injective f) (S : Finset W) :
    PresentedFace ((ℝ ∙ (1 : W→ℝ))⊔K) S ↔
      ∃ x : H, Feasible t x ∧ (∀j,j∈S.map ⟨f,inj⟩ ↔ x.val j=t j) := by
  rw [affine_tight_iff (t:=(1 : W→ℝ)) (fun _ => zero_lt_one) (contactMap_center f live positive center)]
  rw [← contact_face f inj live positive S]
  constructor
  · rintro ⟨⟨_,⟨y,rfl⟩⟩,ok,eq⟩
    refine ⟨y,fun w => (div_le_one (positive _)).mp (ok w),fun w => ?_⟩
    rw [← eq,mem_active]
    exact div_eq_one_iff_eq (positive _).ne'
  rintro ⟨y,ok,zeros⟩
  let z : K := ⟨Φ y,y,rfl⟩
  refine ⟨z,fun w => (div_le_one (positive _)).mpr (ok w),Finset.ext fun w => ?_⟩
  rw [mem_active,zeros]
  exact div_eq_one_iff_eq (positive _).ne'

#print axioms contactMap_rank
#print axioms contactMap_faces
end KiwiLean.R420.DualPivot
