module

public import KiwiLean.R420.MovingOrigin
import Mathlib.Tactic.LinearCombination

/-! # Injectivity of the restriction of quadrics

If an element of the kernel of multiplication restricts to zero
modulo the angular parameters at o, write it as ∑ θᵢ sᵢ. Along
o + t δ, cancellation gives ∑ δᵢ sᵢ in the moving parameter span.
Testing this at two displacements proves that the original quadratic
form vanishes identically. No syzygy presentation is required. -/

public section
noncomputable section
namespace KiwiLean.R420.Origin
open Set Filter Topology
set_option autoImplicit false

variable {ι V D : Type*} [Fintype ι]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup D] [Module ℝ D]
  (B : V →ₗ[ℝ] V →ₗ[ℝ] D) (p : ι → V) (l : V)

theorem shift (o δ : ι → ℝ) (s : ι → V) (t : ℝ) :
    angular B p l (o + t • δ) s =
      angular B p l o s - t • B l (∑ i, δ i • s i) := by
  have eq (j : ι) : p j - (o + t • δ) j • l =
      p j - o j • l - t • δ j • l := by
    rw [Pi.add_apply,Pi.smul_apply,add_smul,sub_sub,smul_eq_mul,mul_smul]
  simp only [angular,eq,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    Finset.sum_sub_distrib,map_sum,Finset.smul_sum]

theorem restriction_injective {o : ι → ℝ} (near : ∀ᶠ u in 𝓝 o, Cancels B p l u)
    (ψ : V →ₗ[ℝ] ℝ) (hl : ψ l = 1) (hp : ∀ i, ψ (p i) = o i)
    {s : ι → V} (zero : angular B p l o s = 0) (φ : V →ₗ[ℝ] ℝ) :
    ∑ i, φ (p i - o i • l) * φ (s i) = 0 := by
  let δ : ι → ℝ := fun i => φ (p i - o i • l)
  let v : V := ∑ i, δ i • s i
  have line : Tendsto (fun t : ℝ => o + t • δ) (𝓝 0) (𝓝 o) := by
    simpa using (show Continuous (fun t : ℝ => o + t • δ) by fun_prop).tendsto 0
  have both : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      (Cancels B p l (o + t • δ) ∧ Cancels B p l (o + (-t) • δ)) ∧ t ≠ 0 :=
    (((line.eventually near).and (by
      have n : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
        simpa using continuous_neg.tendsto (0 : ℝ)
      exact n.eventually (line.eventually near))).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin
  have test (t : ℝ) (tn : t ≠ 0) (can : Cancels B p l (o + t • δ)) :
      (1 - t * φ l) * ψ v + t * φ v = 0 := by
    let F := (1 - t * φ l) • ψ + t • φ
    have ann : Submodule.span ℝ (range fun i => p i - (o + t • δ) i • l) ≤
        LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker]
      simp only [F,LinearMap.add_apply,LinearMap.smul_apply,map_sub,map_smul,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul,hp,hl,δ]
      ring
    have a : B l ((-t) • v) = angular B p l (o + t • δ) s := by
      rw [shift,zero,zero_sub,map_smul,neg_smul]
    have m := LinearMap.mem_ker.mp (ann (can _ _ a))
    rw [map_smul,smul_eq_mul] at m
    exact (mul_eq_zero.mp m).resolve_left (neg_ne_zero.mpr tn)
  obtain ⟨t,⟨a,b⟩,tn⟩ := both.exists
  have z : ψ v = 0 := by
    linear_combination (test t tn a + test (-t) (neg_ne_zero.mpr tn) b) / 2
  have eq := test t tn a
  rw [z,mul_zero,zero_add] at eq
  have val := (mul_eq_zero.mp eq).resolve_left tn
  simpa only [v,map_sum,map_smul,smul_eq_mul,δ] using val

#print axioms restriction_injective
end KiwiLean.R420.Origin
