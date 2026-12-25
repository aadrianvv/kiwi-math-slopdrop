module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section

/-! # A common annihilator for a commuting family

If the images of a commuting family of endomorphisms of a finite
dimensional space lie in a proper subspace, the maps have a common
nonzero kernel vector. We use Fitting decomposition on a minimal
invariant subspace whose image in the given quotient is nonzero.
-/
namespace KiwiLean.R420
open Module Filter
set_option autoImplicit false

variable {ι T K : Type*} [Field K] [AddCommGroup T] [Module K T]

namespace Annihilator

@[expose] def Stable (M : ι → End K T) (U : Submodule K T) :=
  ∀ i, ∀ x ∈ U, M i x ∈ U

variable {M : ι → End K T} (comm : ∀ i j x, M i (M j x) = M j (M i x))

include comm in
private theorem stable_inter (a : ι) (n : ℕ) {U : Submodule K T} (h : Stable M U) :
    Stable M (U ⊓ ((M a)^n).ker) := by
  intro i x hx
  have eq (b : T) : M i ((M a ^ n) b) = (M a ^ n) (M i b) := by
    clear hx
    induction n with
    | zero => rw [pow_zero,End.one_apply,End.one_apply]
    | succ k ih => rw [pow_succ',End.mul_apply,End.mul_apply,comm,ih]
  refine ⟨h i _ hx.1,LinearMap.mem_ker.mpr ?_⟩
  rw [← eq,LinearMap.mem_ker.mp hx.2,map_zero]

variable [FiniteDimensional K T]

private theorem fitting {U : Submodule K T} {H : Submodule K T} (a : ι)
    (h : Stable M U) (maps : ∀ x, M a x ∈ H) (bad : ¬ U ≤ H) :
    ∃ n : ℕ, ¬ U ⊓ ((M a)^n).ker ≤ H := by
  let L : End K U := (M a).restrict (h a)
  have eq (n : ℕ) (u : U) : ((L ^ n) u : T) = (M a ^ n) u := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ' (M a),End.mul_apply,End.mul_apply,← ih]
      rfl
  obtain ⟨n,hf,hn⟩ := ((LinearMap.eventually_isCompl_ker_pow_range_pow L).and
    (eventually_gt_atTop 0)).exists
  refine ⟨n,fun hle => bad ?_⟩
  intro x hx
  have mem : (⟨x,hx⟩ : U) ∈ (L ^ n).ker ⊔ (L ^ n).range := by
    rw [hf.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u,hu,_,⟨z,rfl⟩,e⟩ := Submodule.mem_sup.mp mem
  have t := congrArg Subtype.val e
  rw [Submodule.coe_add,eq] at t
  change _ = x at t
  rw [← t]
  apply H.add_mem
  · apply hle
    refine ⟨u.property,LinearMap.mem_ker.mpr ?_⟩
    rw [← eq,LinearMap.mem_ker.mp hu,Submodule.coe_zero]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ',End.mul_apply]
  exact maps _

include comm in
theorem common {H : Submodule K T} (proper : H ≠ ⊤)
    (maps : ∀ i x, M i x ∈ H) :
    ∃ x : T, x ≠ 0 ∧ ∀ i, M i x = 0 := by
  let S := {U : Submodule K T | Stable M U ∧ ¬ U ≤ H}
  obtain ⟨U,⟨st,bad⟩,minimal⟩ := wellFounded_lt.has_min S
    ⟨⊤,fun _ _ _ => Submodule.mem_top,fun p => proper (top_unique p)⟩
  let R := {E : Submodule K T | E ≤ U ∧ Stable M E ∧ E ≠ ⊥}
  obtain ⟨E,⟨le,stable,ne⟩,least⟩ := wellFounded_lt.has_min R
    ⟨U,le_rfl,st,fun e => bad (e.symm ▸ bot_le)⟩
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨x,nz,fun a => ?_⟩
  by_contra nonzero
  have imp (y : T) (hy : y ∈ E) (z : M a y = 0) : y = 0 := by
    by_contra yn
    have low : E ⊓ (M a).ker < E :=
      lt_of_le_not_ge inf_le_left (fun incl => nonzero (LinearMap.mem_ker.mp (incl hx).2))
    apply least _ ⟨inf_le_left.trans le,?_,?_⟩ low
    · simpa only [pow_one] using stable_inter comm a 1 stable
    · exact fun eq => yn (show y ∈ (⊥ : Submodule K T) by
        rw [← eq]; exact ⟨hy,LinearMap.mem_ker.mpr z⟩)
  have pow_mem (n : ℕ) : (M a ^ n) x ∈ E ∧ (M a ^ n) x ≠ 0 := by
    induction n with
    | zero => simpa using And.intro hx nz
    | succ k ih =>
      rw [pow_succ',End.mul_apply]
      exact ⟨stable a _ ih.1,fun hz => ih.2 (imp _ ih.1 hz)⟩
  obtain ⟨n,hn⟩ := fitting a st (maps a) bad
  apply minimal _ ⟨stable_inter comm a n st,hn⟩
  exact lt_of_le_not_ge inf_le_left (fun incl =>
    (pow_mem n).2 (LinearMap.mem_ker.mp (incl (le hx)).2))

#print axioms common
end Annihilator
end KiwiLean.R420
