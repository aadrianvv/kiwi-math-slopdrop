import KiwiLean.P25b.UniformSplit

/-! R408. A binary operation with its two one-sided transfers.
The true child is first, the false child second. -/

namespace KiwiLean.P25b.Normalize
set_option autoImplicit false

structure Branch (C : ℕ → Type*) where
  edge : Bool → Transfers C
  join : ∀ i j, C i → C j → C (i+j)

namespace Branch
variable {C : ℕ → Type*} {U : Type*} [Group U]

def change (φ : U →* Transfers C) (o : Branch C) (w : Bool → U) : Branch C where
  edge i := o.edge i * φ (w i)
  join i j a b := o.join i j (φ (w true) i a) (φ (w false) j b)

def inputs (φ : U →* Transfers C) : Inputs φ (Branch C) Bool where
  edge := Branch.edge
  change := change φ
  comp := by
    intro o w v
    unfold change
    simp only [Pi.mul_apply,map_mul,mul_assoc]
    rfl
  move := fun _ _ _ => rfl

#print axioms inputs
end Branch
end KiwiLean.P25b.Normalize
