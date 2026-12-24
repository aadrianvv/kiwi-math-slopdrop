module

public import KiwiLean.P26a.CartierRows
public import KiwiLean.P26a.LowerSocle

public section

/-!
# Sum-of-variables anisotropy in characteristic two

Differentiating the Cartier functional shows all cubic multiples vanish.
The lower socle theorem successively removes each of the three factors.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Cartier

open MvPolynomial Stars Canonical

variable {V F K : Type*} [Field F] [Field K] [Algebra F K] [CharP K 2]
    [DecidableEq V] [Fintype V] {Δ : Complex V} {θ : Fin 5 → V → K}

theorem anisotropy (h : Complex.HomologySphere 5 Δ) (piv : Pivots Δ θ)
    (dirs : Directions F θ) {q : MvPolynomial V K} (hom : q.IsHomogeneous 2)
    (mem : q^2 * ∑ v, X v ∈ Δ.reduced θ) : q ∈ Δ.reduced θ := by
  let _ : HomologyField K := ⟨Or.inr inferInstance⟩
  apply no_socle h piv (by decide : 2 < 5) hom
  intro a
  apply no_socle h piv (by decide : 3 < 5) ((isHomogeneous_X K a).mul hom)
  intro b
  apply no_socle h piv (by decide : 4 < 5)
    ((isHomogeneous_X K b).mul ((isHomogeneous_X K a).mul hom))
  exact triple_zero dirs mem a b

theorem mod_two (h : Complex.HomologySphere 5 Δ) :
    SumAnisotropy Δ (generic (ZMod 2) V) := by
  intro x hx zero
  rw [← component] at hx
  obtain ⟨q,hq,rfl⟩ := hx
  let θ := generic (ZMod 2) V
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply anisotropy h (generic_pivots (ZMod 2) h.homology.dim) (generic_directions _ _)
    ((mem_homogeneousSubmodule _ _).mp hq)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Canonical.project Δ θ (q^2 * ∑ v, X v) = 0
  rw [map_mul,map_pow,map_sum,mul_comm,sq,← mul_assoc]
  exact zero

#print axioms anisotropy
#print axioms mod_two

end KiwiLean.P26a.FaceRing.Cartier
