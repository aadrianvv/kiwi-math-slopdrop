module

public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical
variable {X Y Q : Type*}

theorem zmod_two_add_self (x : ZMod 2) : x+x=0 := by
  rw [←two_mul]
  change ((↑(2:ℕ) : ZMod 2)*x)=0
  rw [ZMod.natCast_self,zero_mul]

def collapsePairs (u v : Q → X) : (X → ZMod 2) →ₗ[ZMod 2] (Q → ZMod 2) where
  toFun x q := x (u q) + x (v q)
  map_add' x y := by funext q; simp only [Pi.add_apply]; abel
  map_smul' a x := by funext q; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_add]

theorem collapsePairs_surj (u v : Q → X) (hu : Function.Injective u)
    (huv : ∀ q r, u q ≠ v r) :
    Function.Surjective (collapsePairs u v) := by
  intro z
  let x (a : X) : ZMod 2 := if h : ∃ q, u q=a then z h.choose else 0
  refine ⟨x,?_⟩
  funext q
  change x (u q)+x (v q)=z q
  have H : ∃ q',u q'=u q := ⟨q,rfl⟩
  have K : ¬∃ q',u q'=v q := fun ⟨q',h⟩=>huv q' q h
  simp only [x,dite_eq_left H,dite_eq_right K,add_zero]
  exact congrArg z (hu H.choose_spec)

def pullAlong (p : X → Y) : (Y → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2) where
  toFun x a := x (p a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullAlong_range_eq_collapsePairs_ker
    (p : X → Y) (hp : Function.Surjective p) (u v : Q → X)
    (hpair : ∀ q, p (u q)=p (v q))
    (hcover : ∀ a b, p a=p b → a=b ∨
      ∃ q, (a=u q ∧ b=v q) ∨ (a=v q ∧ b=u q)) :
    (pullAlong p).range = (collapsePairs u v).ker := by
  apply le_antisymm
  · rintro x ⟨z,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext q
    change z (p (u q))+z (p (v q))=0
    rw [hpair q,zmod_two_add_self]
  · intro x hx
    have H := LinearMap.mem_ker.mp hx
    obtain ⟨s,hs⟩ := hp.hasRightInverse
    refine ⟨fun y=>x (s y),?_⟩
    funext a
    change x (s (p a)) = x a
    rcases hcover (s (p a)) a (hs _) with h|⟨q,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩
    · rw [h]
    · rw [h₁,h₂]
      have h := congrFun H q
      change x (u q)+x (v q)=0 at h
      have hh := zmod_two_add_self (x (v q))
      exact add_right_cancel (h.trans hh.symm)
    · rw [h₁,h₂]
      have h := congrFun H q
      change x (u q)+x (v q)=0 at h
      have hh := zmod_two_add_self (x (v q))
      exact (add_right_cancel (h.trans hh.symm)).symm

#print axioms collapsePairs_surj
#print axioms pullAlong_range_eq_collapsePairs_ker
end KiwiLean.Speyer.Structure.Cells
