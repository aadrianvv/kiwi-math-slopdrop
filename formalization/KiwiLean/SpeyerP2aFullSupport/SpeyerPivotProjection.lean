module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators
variable {A B K : Type*} [Fintype A] [AddCommGroup K]

/-- Merge the two pivot coordinates. The first block's total provides
    exactly the missing coordinate, over the integers as well as over the reals. -/
def pivotMerge (z : (A → K) × (B → K) × K × K) : (A → K) × (B → K) × K :=
  (z.1,z.2.1,z.2.2.1+z.2.2.2)

def pivotUnmerge (d : K) (z : (A → K) × (B → K) × K) :
    (A → K) × (B → K) × K × K :=
  (z.1,z.2.1,d - ∑ a, z.1 a,z.2.2 - (d - ∑ a, z.1 a))

theorem pivotMerge_rightInverse (d : K) :
    Function.RightInverse (pivotUnmerge (A:=A) (B:=B) d) pivotMerge := by
  rintro ⟨u,v,t⟩
  simp [pivotMerge,pivotUnmerge]

theorem pivotUnmerge_block_sum (d : K) (z : (A → K) × (B → K) × K) :
    (∑ a, (pivotUnmerge d z).1 a) + (pivotUnmerge d z).2.2.1 = d := by
  dsimp [pivotUnmerge]
  abel

theorem pivotUnmerge_left_at (d : K) (z : (A → K) × (B → K) × K × K)
    (hz : (∑ a, z.1 a) + z.2.2.1 = d) : pivotUnmerge d (pivotMerge z) = z := by
  rcases z with ⟨u,v,a,b⟩
  dsimp [pivotUnmerge,pivotMerge] at hz ⊢
  subst d
  simp

def pivotProjectionEquiv (d : K) :
    {z : (A → K) × (B → K) × K × K // (∑ a, z.1 a) + z.2.2.1 = d}
      ≃ ((A → K) × (B → K) × K) where
  toFun z := pivotMerge z.val
  invFun z := ⟨pivotUnmerge d z,pivotUnmerge_block_sum d z⟩
  left_inv z := Subtype.ext (pivotUnmerge_left_at d z.val z.property)
  right_inv := pivotMerge_rightInverse d

#print axioms pivotProjectionEquiv

omit [Fintype A] in
theorem pivotMerge_add (x y : (A → K) × (B → K) × K × K) :
    pivotMerge (x+y) = pivotMerge x + pivotMerge y := by
  rcases x with ⟨u,v,a,b⟩
  rcases y with ⟨u',v',a',b'⟩
  simp only [pivotMerge,Prod.mk_add_mk,Prod.mk.injEq,true_and]
  abel

theorem pivotUnmerge_natural {R : Type*} [AddCommGroup R] (f : K →+ R) (d : K)
    (u : A → K) (v : B → K) (x : K) :
    (f ∘ u,f ∘ v,f (pivotUnmerge d (u,v,x)).2.2.1,f (pivotUnmerge d (u,v,x)).2.2.2) =
      pivotUnmerge (f d) (f ∘ u,f ∘ v,f x) := by
  simp [pivotUnmerge,map_sum,Function.comp_def]

#print axioms pivotUnmerge_natural
end KiwiLean.Speyer.Structure
