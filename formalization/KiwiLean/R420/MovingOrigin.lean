module

public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.Abel
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.BilinearMap

/-! # Lifting quadratic relations by moving just one coordinate

In §3 of AFFINE, a decomposition of a fixed quadric is given at each
interior origin. Compare the original decomposition at o with one at
o + t eᵢ. In the new quotient their difference gives
ℓ (Z' - Z - t sᵢ) = 0. Cancellation there suffices, even if the choices
of decompositions vary discontinuously. -/

public section
noncomputable section
namespace KiwiLean.R420.Origin
open Set Filter Topology
set_option autoImplicit false

variable {ι V D : Type*} [Fintype ι]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup D] [Module ℝ D]
  (B : V →ₗ[ℝ] V →ₗ[ℝ] D) (p : ι → V) (l : V)

/-- Degree two part of the angular parameter ideal, in coordinates. -/
@[expose] def angular (o : ι → ℝ) (s : ι → V) : D :=
  ∑ i, B (p i - o i • l) (s i)

theorem angular_sub (o : ι → ℝ) (s r : ι → V) :
    angular B p l o (s-r) = angular B p l o s - angular B p l o r := by
  unfold angular
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => map_sub _ _ _

theorem move (o : ι → ℝ) (s : ι → V) (i : ι) (t : ℝ) [DecidableEq ι] :
    angular B p l (o + Pi.single i t) s = angular B p l o s - t • B l (s i) := by
  have eq (j : ι) : p j - (o + Pi.single i t : ι → ℝ) j • l =
      p j - o j • l - (Pi.single i t : ι → ℝ) j • l := by
    rw [Pi.add_apply,add_smul,sub_sub]
  simp only [angular,eq,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne]
  simp

/-- Injectivity of multiplication by ℓ from degree one to degree two,
expressed before passing to the angular quotient. -/
@[expose] def Cancels (o : ι → ℝ) : Prop :=
  ∀ v : V, ∀ s : ι → V, B l v = angular B p l o s →
    v ∈ Submodule.span ℝ (range fun i => p i - o i • l)

theorem lift_coefficients {L : Submodule ℝ V} (hp : ∀ i, p i ∈ L) (hl : l ∈ L)
    {Q : D} {o : ι → ℝ}
    (near : ∀ᶠ u in 𝓝 o, Cancels B p l u ∧
      ∃ z ∈ L, ∃ s, Q = B l z + angular B p l u s)
    {z : V} (hz : z ∈ L) {s : ι → V} (e : Q = B l z + angular B p l o s) :
    ∀ i, s i ∈ L := by
  classical
  intro i
  have c : Continuous (fun t : ℝ => o + Pi.single i t) := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j
      simp only [Pi.add_apply,Pi.single_eq_same]
      fun_prop
    simp only [Pi.add_apply,Pi.single_eq_of_ne h]
    exact continuous_const
  have limit : Tendsto (fun t : ℝ => o + Pi.single i t) (𝓝[≠] 0) (𝓝 o) := by
    have a := c.tendsto 0
    simp only [Pi.single_zero,add_zero] at a
    exact a.mono_left nhdsWithin_le_nhds
  obtain ⟨t,⟨cancel,y,hy,r,ey⟩,ht⟩ :=
    ((limit.eventually near).and self_mem_nhdsWithin).exists
  have h : B l (y-z-t • s i) = angular B p l (o + Pi.single i t) (s-r) := by
    rw [map_sub,map_sub,map_smul,angular_sub,move B p l o s]
    rw [e] at ey
    have w := congrArg (fun d => d - B l z - t • B l (s i) - angular B p l (o + Pi.single i t) r) ey.symm
    exact (by abel : B l y - B l z - t • B l (s i) = B l y + angular B p l (o + Pi.single i t) r - B l z -
      t • B l (s i) - angular B p l (o + Pi.single i t) r).trans (w.trans (by abel))
  have sub : Submodule.span ℝ (range fun j => p j - (o + Pi.single i t : ι → ℝ) j • l) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact L.sub_mem (hp j) (L.smul_mem _ hl)
  have a := L.sub_mem (L.sub_mem hy hz) (sub (cancel _ _ h))
  rw [sub_sub_cancel] at a
  simpa [inv_smul_smul₀ (show t ≠ 0 from ht)] using L.smul_mem t⁻¹ a

#print axioms lift_coefficients
end KiwiLean.R420.Origin
