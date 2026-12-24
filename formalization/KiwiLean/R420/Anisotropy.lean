module

public import KiwiLean.R420.EvenCartier
public import KiwiLean.R420.Integral

/-! # Anisotropy in all even dimensions

A primitive homogeneous representative remains nonzero after reducing
modulo two. Its square spans the top component there, so the very same
square spans in characteristic zero by rank comparison. The top component
is nonzero by the absence of a lower socle. -/

public section
noncomputable section
namespace KiwiLean.R420
open P26a.FaceRing P26a.FaceRing.Stars P26a.FaceRing.Canonical
open P26a.FaceRing.Lift MvPolynomial
set_option autoImplicit false

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {d s : ℕ}
    {Δ : P26a.FaceRing.Complex V}

theorem top_ne {K : Type*} [Field K] [HomologyField K]
    (h : Complex.HomologySphere d Δ) {θ : Fin d → V → K} (piv : Pivots Δ θ) :
    linear Δ θ ^ d ≠ ⊥ := by
  intro bot
  let _ := Canonical.nontrivial Δ θ
  have one : (1 : MvPolynomial V K) ∈ Δ.reduced θ := by
    apply Even.strip h piv (Nat.zero_add d) (by exact isHomogeneous_one _ _)
    intro a
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Canonical.project Δ θ ((∏ i, X (a i)) * 1) = 0
    rw [mul_one]
    show Canonical.project Δ θ (word K a) ∈ (⊥ : Submodule K (Canonical.Ring Δ θ))
    rw [← bot,← component]
    exact ⟨_,(mem_homogeneousSubmodule _ _).mpr (word_hom K a),rfl⟩
  apply one_ne_zero (α:=Canonical.Ring Δ θ)
  rw [← map_one (Canonical.project Δ θ)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr one

theorem generic_anisotropy (h : Complex.HomologySphere d Δ) (hd : d = s+s)
    {q : MvPolynomial V (Functions d V ℚ)} (hom : q.IsHomogeneous s)
    (mem : q^2 ∈ Δ.reduced (parameters d V ℚ)) : q ∈ Δ.reduced (parameters d V ℚ) := by
  let z : Fin d → V → MvPolynomial (Fin d × V) ℤ := fun i v => X (i,v)
  have spec (F : Type) [Field F] : rows z (specialize _ F) = parameters d V F := by
    funext i v
    exact specialize_X F (i,v)
  have lo : rows z (low _) = parameters d V (ZMod 2) := spec (ZMod 2)
  have hi : rows z (high _) = parameters d V ℚ := spec ℚ
  rw [← hi] at mem ⊢
  let π := Canonical.project Δ (rows z (high _))
  have pure : π q ∈ linear Δ (rows z (high _)) ^ s := by
    rw [← component]
    exact ⟨_,(mem_homogeneousSubmodule _ _).mpr hom,rfl⟩
  by_contra bad
  have nz : π q ≠ 0 := fun e => bad (Ideal.Quotient.eq_zero_iff_mem.mp e)
  obtain ⟨p,hp,pnz,t,eq⟩ := lift_homogeneous pure nz
  have hp2 : (p^2).IsHomogeneous d := by simpa only [sq,← hd] using hp.mul hp
  have mod2 : Canonical.project Δ (rows z (low _)) (MvPolynomial.map (low _) (p^2)) ≠ 0 := by
    intro van
    apply pnz
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [lo]
    apply Even.mod_two h hd (hp.map _)
    rw [map_pow,lo] at van
    exact Ideal.Quotient.eq_zero_iff_mem.mp van
  have piv : Pivots Δ (rows z (low _)) := by rw [lo]; exact generic_pivots _ h
  have full := spanning (injective _) (fun _ : Unit => p^2) (fun _ => hp2)
    (top_generated h piv.interpolate hp2 mod2)
  have nonzero : linear Δ (rows z (high _)) ^ d ≠ ⊥ := by
    rw [hi]
    exact top_ne h (generic_pivots ℚ h)
  apply nonzero
  apply bot_unique
  apply full.trans
  apply Submodule.span_le.mpr
  rintro _ ⟨_,rfl⟩
  change Canonical.project Δ (rows z (high _)) (MvPolynomial.map (high _) (p^2)) = 0
  have van : π (q^2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr mem
  rw [map_pow,map_pow,eq,smul_pow,← map_pow,van,smul_zero]

#print axioms generic_anisotropy
end KiwiLean.R420
