module

public import KiwiLean.R420.DoubleCommutator

public section

/-! # Exchange for an invisible linear form

On a homogeneous submodule E suppose x a = ℓ F(a). Varying ℓ in
direction u yields u F(a) + ℓ G(a) = y a. This already forces G to
commute with F. In the bilinear pairing taking (a,b) to u a b, the
resulting double commutator vanishes. This proof works in the ring
itself and uses no choice of eigenvectors or derivative of a projector.
-/
noncomputable section
namespace KiwiLean.R420
open Module
set_option autoImplicit false

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {E : Submodule K A} {l x u y : A} {F : Module.End K E}

@[expose] def Regular (E : Submodule K A) (l : A) :=
  ∀ a : E, l * (a : A) = 0 → a = 0

@[expose] def Represents (E : Submodule K A) (l x : A) (F : Module.End K E) :=
  ∀ a : E, l * (F a : A) = x * (a : A)

@[expose] def Variation (l x u y : A) (F : Module.End K E) (G : E → E) :=
  Represents E l x F ∧ ∀ a : E, u * (F a : A) + l * (G a : A) = y * (a : A)

theorem variation_commutes {G : E → E} (reg : Regular E (l^2))
    (h : Variation l x u y F G) (a : E) : F (G a) = G (F a) := by
  apply sub_eq_zero.mp
  apply reg
  rw [Submodule.coe_sub,mul_sub,sq,mul_assoc,mul_assoc,sub_eq_zero,h.1]
  calc
    _ = x * (l * (G a : A)) := mul_left_comm _ _ _
    _ = x * (y * (a : A) - u * (F a : A)) := by rw [← h.2,add_sub_cancel_left]
    _ = l * (y * (F a : A) - u * (F (F a) : A)) := by
      rw [mul_sub,mul_sub,mul_left_comm x y,mul_left_comm x u,mul_left_comm l y,
        mul_left_comm l u,h.1,h.1]
    _ = _ := by rw [← h.2,add_sub_cancel_left]

@[expose] def scaledProduct (E : Submodule K A) (u : A) : E →ₗ[K] E →ₗ[K] A :=
  LinearMap.mk₂ K (fun a b : E => u * ((a : A) * b))
    (fun a b c => by simp [add_mul,mul_add]) (fun a b c => by simp)
    (fun a b c => by simp [mul_add]) (fun a b c => by simp)

theorem multiplier_semisimple [FiniteDimensional K E] (tr : A →ₗ[K] K)
    (an : ∀ a : E, tr ((l * (a : A)) ^ 2) = 0 → a = 0)
    (h : Represents E l x F) : F.IsSemisimple := by
  let B : E →ₗ[K] E →ₗ[K] K := LinearMap.mk₂ K (fun a b : E => tr ((l * a) * (l * b)))
    (fun _ _ _ => by simp [mul_add,add_mul]) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp)
  apply P26a.PencilSemisimple.anisotropic_selfAdjoint_isSemisimple B
  · intro a b
    change tr ((l * (a:A)) * (l * b)) = tr ((l * (b:A)) * (l * a))
    rw [mul_comm]
  · intro a ha
    apply an
    rw [sq]
    exact ha
  intro a b
  change tr ((l * (F a:A)) * (l * b)) = tr ((l * (a:A)) * (l * F b))
  rw [h,h]
  congr 1
  ac_rfl

theorem variation_exchange [FiniteDimensional K E] [PerfectField K] {G : E → E}
    (reg : Regular E (l^2)) (semi : F.IsSemisimple)
    (h : Variation l x u y F G) (a b : E) :
    u * ((F a : A) * b) = u * ((a : A) * F b) := by
  let B := scaledProduct E u
  let S := (B.comp F) - (B.flip.comp F).flip
  have formula (c d : E) :
      S c d = l * ((c:A) * G d) - l * ((G c:A) * d) := by
    change u * ((F c:A) * d) - u * ((c:A) * F d) = _
    rw [← mul_assoc,mul_left_comm u (c:A),mul_left_comm l (c:A),← mul_assoc l,
      eq_sub_of_add_eq (h.2 c),eq_sub_of_add_eq (h.2 d)]
    ring
  have balance (c d : E) : S (F c) d = S c (F d) := by
    rw [formula,formula,← variation_commutes reg h c,← variation_commutes reg h d,
      ← mul_assoc,← mul_assoc, mul_left_comm l (c:A),mul_left_comm l (G c:A),
      h.1,h.1,h.1,h.1]
    ring
  apply commutator_zero F B S _ balance semi
  intro c d
  change B (F c) d = B c (F d) + (B (F c) d - B c (F d))
  abel

#print axioms variation_exchange
#print axioms multiplier_semisimple
end KiwiLean.R420
