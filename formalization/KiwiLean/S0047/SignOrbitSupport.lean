import KiwiLean.S0047.SignOrbit
import OAI.RepresentationTheory.Saxl.SpechtDuality

/-! A signed orbit of two transverse row/column tabloid singletons is nonzero.
Averaging a factor over a subgroup fixing the other factor gives its actual projection
into the corresponding Specht without changing the seed's global sign orbit. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl
open scoped TensorProduct
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

private def signOperator (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) : Module.End ℂ V :=
  ∑ g : Equiv.Perm (Fin n), signC g • ρ g

private lemma signOperator_apply (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) (x : V) :
    signOperator ρ x = signOrbit ρ x := by simp only [signOperator,signOrbit,LinearMap.sum_apply,LinearMap.smul_apply]

private lemma signOrbit_subgroup {G : Subgroup (Equiv.Perm (Fin n))} [Fintype G]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) (x : V) :
    signOrbit ρ (∑ h : G, signC h.val • ρ h.val x) = (Fintype.card G : ℂ) • signOrbit ρ x := by
  rw [←signOperator_apply,map_sum]
  simp only [map_smul,signOperator_apply,signOrbit_shift,smul_smul,signC_mul_self,one_smul,Finset.sum_const,
    Finset.card_univ,Nat.cast_smul_eq_nsmul]

private lemma signOrbit_tmul_average (ρ : Representation ℂ (Equiv.Perm (Fin n)) V)
    (H : Subgroup (Equiv.Perm (Fin n))) [Fintype H] (x y : V) (hy : ∀ h : H, ρ h.val y = y) :
    signOrbit (ρ.tprod ρ) ((∑ h : H, signC h.val • ρ h.val x) ⊗ₜ[ℂ] y) =
      (Fintype.card H : ℂ) • signOrbit (ρ.tprod ρ) (x ⊗ₜ[ℂ] y) := by
  rw [←signOrbit_subgroup]
  congr 1
  rw [TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl; intro h _
  simp only [Representation.tprod_apply,TensorProduct.map_tmul,hy,TensorProduct.smul_tmul']

/-- If an equivariant endomorphism fixes the signed average of the first factor over
a subgroup fixing the second, it does not change the full signed orbit sum. -/
theorem signed_orbit_same_left (ρ : Representation ℂ (Equiv.Perm (Fin n)) V)
    (P : Representation.IntertwiningMap ρ ρ) (H : Subgroup (Equiv.Perm (Fin n))) [Fintype H]
    (x y : V) (hy : ∀ h : H, ρ h.val y = y)
    (hx : P (∑ h : H, signC h.val • ρ h.val x) = ∑ h : H, signC h.val • ρ h.val x) :
    signOrbit (ρ.tprod ρ) (P x ⊗ₜ[ℂ] y) = signOrbit (ρ.tprod ρ) (x ⊗ₜ[ℂ] y) := by
  apply (smul_right_injective (V ⊗[ℂ] V) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card H : ℂ) ≠ 0))
  change (Fintype.card H : ℂ) • signOrbit (ρ.tprod ρ) (P x ⊗ₜ[ℂ] y) = (Fintype.card H : ℂ) • signOrbit (ρ.tprod ρ) (x ⊗ₜ[ℂ] y)
  rw [←signOrbit_tmul_average ρ H (P x) y hy,←signOrbit_tmul_average ρ H x y hy]
  have E : P (∑ h : H, signC h.val • ρ h.val x) = ∑ h : H, signC h.val • ρ h.val (P x) := by
    rw [map_sum]; apply Finset.sum_congr rfl; intro h _
    rw [map_smul]
    exact congrArg (signC h.val • ·) (LinearMap.congr_fun (P.isIntertwining' h.val) x)
  rw [←E,hx]

private def wordPairEntry {d : ℕ} (a b : Fin n → Fin d) : Module.Dual ℂ
    (WordSpace n d ⊗[ℂ] WordSpace n d) := TensorProduct.lift {
  toFun := fun x => x a • LinearMap.proj b
  map_add' := by intro x y; simp only [Pi.add_apply,add_smul]
  map_smul' := by intro c x; simp only [Pi.smul_apply,smul_smul,smul_eq_mul,RingHom.id_apply] }

private lemma wordPairEntry_tmul {d : ℕ} (a b : Fin n → Fin d) (x y : WordSpace n d) :
    wordPairEntry a b (x ⊗ₜ[ℂ] y) = x a * y b := rfl

/-- The basis coefficient of the signed orbit at its original pair is exactly one
when the two words jointly separate all positions. There is no cancellation. -/
theorem signOrbit_entry_one {d : ℕ} (a b : Fin n → Fin d)
    (hi : Function.Injective fun x => (a x,b x)) :
    wordPairEntry a b (signOrbit ((wordRep n d).tprod (wordRep n d))
      (Pi.single a (1:ℂ) ⊗ₜ[ℂ] Pi.single b (1:ℂ))) = 1 := by
  classical
  unfold signOrbit
  rw [map_sum]
  simp only [map_smul,Representation.tprod_apply,TensorProduct.map_tmul,wordPairEntry_tmul,smul_eq_mul]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro g _ hg
    change signC g * ((Pi.single a (1:ℂ) : WordSpace n d) (a ∘ g) *
      (Pi.single b (1:ℂ) : WordSpace n d) (b ∘ g)) = 0
    by_cases h : a ∘ g = a
    · have h' : b ∘ g ≠ b := by
        intro hb; apply hg; apply Equiv.ext; intro i; exact hi (Prod.ext (congrFun h i) (congrFun hb i))
      simp [h,h']
    · simp [Pi.single_apply,h]
  · simp

theorem signOrbit_singletons_ne_zero {d : ℕ} (a b : Fin n → Fin d)
    (hi : Function.Injective fun x => (a x,b x)) :
    signOrbit ((wordRep n d).tprod (wordRep n d)) (Pi.single a (1:ℂ) ⊗ₜ[ℂ] Pi.single b (1:ℂ)) ≠ 0 := by
  intro h; have H := signOrbit_entry_one a b hi; rw [h,map_zero] at H; exact zero_ne_one H

#print axioms signed_orbit_same_left
#print axioms signOrbit_singletons_ne_zero
end
end KiwiLean.S0047
