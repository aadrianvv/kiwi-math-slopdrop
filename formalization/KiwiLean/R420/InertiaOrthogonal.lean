module

public import KiwiLean.R420.InertiaPull
public import Mathlib.LinearAlgebra.Dual.Lemmas

public section

/-! # A criterion for positivity on an orthogonal complement

Suppose restricting B to the image of L gives minus the previous
pairing C. The complement is positive definite precisely when the
whole negative index of B is accounted for by the positive index of C.
-/
noncomputable section
namespace KiwiLean.R420.Signature
open Module
set_option autoImplicit false

variable {E D : Type*} [AddCommGroup E] [AddCommGroup D] [Module ℝ E] [Module ℝ D]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    {L : D →ₗ[ℝ] E} {N : Submodule ℝ E}

theorem maximal_negative (sym : ∀ x y, B x y = B y x)
    (rank : finrank ℝ B.range = finrank ℝ E)
    (negN : Positive (-B) N) (size : neg B ≤ finrank ℝ N)
    (a : E) (orth : ∀ x ∈ N, B x a = 0) (nz : a ≠ 0) : 0 < B a a := by
  by_contra! h
  let T := ℝ ∙ a
  have zero (x : E) (hx : x ∈ N) (y : E) (hy : y ∈ T) : B x y = 0 := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul,orth _ hx,smul_zero]
  have nonpos (b : E) (hb : b ∈ N ⊔ T) : B b b ≤ 0 := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hb
    rw [map_add B,LinearMap.add_apply,map_add,map_add,sym y x,zero x hx y hy,add_zero,zero_add]
    apply add_nonpos (neg_nonneg.mp (negN.nonneg _ hx))
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul B,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg c) h
  have upper : pos B + finrank ℝ ↥(N ⊔ T : Submodule ℝ E) ≤ finrank ℝ E :=
    QuadraticForm.sigPos_add_finrank_le_of_nonpos
      («Q»:=LinearMap.BilinMap.toQuadraticMap B) nonpos
  have negOrth (x : E) (hx : x ∈ N) (y : E) (hy : y ∈ T) : (-B) x y = 0 :=
    (congrArg Neg.neg (zero x hx y hy)).trans neg_zero
  rw [negN.rank_sup negOrth,show finrank ℝ T = 1 from finrank_span_singleton nz] at upper
  have sz := sum sym
  omega

theorem primitive_iff (sym : ∀ x y, B x y = B y x) (sym' : ∀ x y, C x y = C y x)
    (rank : finrank ℝ B.range = finrank ℝ E)
    (rank' : finrank ℝ C.range = finrank ℝ D)
    (pull : ∀ x, B (L x) (L x) = -C x x) :
    (∀ a, (∀ x, B (L x) a = 0) → a ≠ 0 → 0 < B a a) ↔ neg B = pos C := by
  obtain ⟨⟨P,hP,p₀⟩,⟨N,hN,n₀⟩⟩ := (own C).spaces
  have down (x) : 0 < C x x → 0 < (-B) (L x) (L x) := by
    change 0 < C x x → 0 < -B (L x) (L x)
    rw [pull,neg_neg]
    exact id
  obtain ⟨negLP,lp⟩ := p₀.map down
  constructor
  · intro h
    let g : E →ₗ[ℝ] Dual ℝ D := (B.comp L).flip
    have posK : Positive B g.ker := fun a ha => h a (fun x =>
      DFunLike.congr_fun (LinearMap.mem_ker.mp ha) x)
    have up (x) : 0 < (-C) x x → 0 < B (L x) (L x) := by
      rw [pull]
      exact id
    obtain ⟨posLN,ln⟩ := n₀.map up
    have orth (x) (hx : x ∈ N.map L) (y) (hy : y ∈ g.ker) : B x y = 0 := by
      obtain ⟨u,_,rfl⟩ := hx
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp hy) u
    have bound : finrank ℝ ↥(N.map L ⊔ g.ker : Submodule ℝ E) ≤ pos B :=
      positive_bound (posLN.sup posK sym orth)
    rw [posLN.rank_sup orth,ln,hN] at bound
    have gdim := g.finrank_range_add_finrank_ker
    have le := g.range.finrank_le
    rw [Subspace.dual_finrank_eq] at le
    have a := (sum sym).trans rank
    have b := (sum sym').trans rank'
    have low : pos C ≤ neg B := (lp.trans hP).ge.trans (negative_bound negLP)
    omega
  intro size a orth nz
  apply maximal_negative sym rank negLP (size.trans (lp.trans hP).symm).le a _ nz
  rintro _ ⟨u,_,rfl⟩
  exact orth u

#print axioms primitive_iff
end KiwiLean.R420.Signature
