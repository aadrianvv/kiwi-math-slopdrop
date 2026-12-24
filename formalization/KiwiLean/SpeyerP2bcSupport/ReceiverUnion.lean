module

public import KiwiLean.SpeyerP2bcSupport.TightCutMinima

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set
open scoped Classical
variable {E : Type*}

/-- If both candidate lifts retain a common exterior block with rank d, and
the two distinct exterior parts split after combining them, then the common
block already has rank d before either contraction. -/
theorem receiver_common_rank (r : Set E → ℤ) (hr : Submodular r) (h0 : r ∅=0)
    {X Y Z : Set E} (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (d : ℤ)
    (hX : r (X∪Z)=r X+d) (hY : r (Y∪Z)=r Y+d)
    (hXY' : r ((X∪Y)∪Z)=r X+r Y+d) :
    r Z=d := by
  have E : (X∪Z) ∩ (Y∪Z) = Z := by
    ext i
    simp only [mem_inter_iff,mem_union]
    have K := (Set.disjoint_left.mp hXY) (a:=i)
    tauto
  have U : (X∪Z) ∪ (Y∪Z) = (X∪Y)∪Z := by ext i; simp only [mem_union]; tauto
  have H := hr (X∪Z) (Y∪Z)
  have H₀ := hr X Z
  rw [E,U,hX,hY,hXY'] at H
  rw [Set.disjoint_iff_inter_eq_empty.mp hXZ,h0,hX] at H₀
  omega

#print axioms receiver_common_rank
end KiwiLean.Speyer.Structure.Penultimate
