import KiwiLean.R007.FixedSizeArrays
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
/-! Unbounded side-and-wings configurations, without padding or truncating
the side. Restriction to one true area is exactly the ordinary partition set. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
structure DurfeeCode where
  d : ℕ
  counts : ArrayPair d
instance : MeasurableSpace DurfeeCode := ⊤
instance : DiscreteMeasurableSpace DurfeeCode := inferInstanceAs (@DiscreteMeasurableSpace DurfeeCode ⊤)
def DurfeeCode.area (u:DurfeeCode):ℕ := sizeOfArrays u.d u.counts
def atArea (n:ℕ):Set DurfeeCode := {u|u.area=n}
def codesAtSize (n:ℕ):Nat.Partition n ≃ (atArea n) :=
  (partitionArrays n).trans {
    toFun := fun ⟨d,v⟩=>⟨⟨d,v.val⟩,v.property⟩
    invFun := fun u=>⟨u.val.d,⟨u.val.counts,u.property⟩⟩
    left_inv := by rintro ⟨d,v⟩; rfl
    right_inv := by rintro ⟨⟨d,v⟩,h⟩; rfl }
theorem finite_atArea (n:ℕ):(atArea n).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (codesAtSize n))
theorem code_mk_injective (d:ℕ) : Function.Injective (DurfeeCode.mk d) := by
  intro x y e
  simpa only [DurfeeCode.mk.injEq,heq_eq_eq,true_and] using e
#print axioms codesAtSize
#print axioms finite_atArea
end KiwiLean.R007