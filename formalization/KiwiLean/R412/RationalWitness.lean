import KiwiLean.R412.QuadraticStep
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# R412: real witnesses for a rational adaptive search

The guessed positions, lengths and collapsed distances need not be
rational. For a finite family of rational inequalities, approximate the
identity pointwise by rational-linear maps into the rationals. A single
map preserves the sign of all positive slacks and all zero slacks.
This is only an existence argument: the algorithm does not construct
the approximants or enumerate the family.
-/

set_option autoImplicit false
open Filter Topology Module

namespace KiwiLean.R412.Adaptive

theorem rational_maps :
    ∃ f : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x : ℝ, Tendsto (fun n => (f n x : ℝ)) atTop (𝓝 x) := by
  let b := Free.chooseBasis ℚ ℝ
  choose v _ _ hv using fun i => Real.exists_seq_rat_strictMono_tendsto (b i)
  refine ⟨fun n => b.constr ℚ (fun i => v i n), fun x => ?_⟩
  have he := b.linearCombination_repr x
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at he
  simp only [Basis.constr_apply,Finsupp.sum,Rat.cast_sum,Rat.smul_def,Rat.cast_id,Rat.cast_mul]
  conv_rhs => rw [← he]
  simp only [Rat.smul_def]
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hv i)

theorem rational_signs {ι : Type*} [Finite ι] (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ i, 0 ≤ f (s i) := by
  obtain ⟨g,hg⟩ := rational_maps
  have he (x : ℝ) (hx : 0 < x) : ∀ᶠ n in atTop, 0 < g n x := by
    filter_upwards [(hg x).eventually (lt_mem_nhds hx)] with n hn
    exact_mod_cast (show (0:ℝ) < g n x from hn)
  have hall : ∀ᶠ n in atTop, ∀ i, 0 ≤ g n (s i) := by
    refine eventually_all.mpr fun i => ?_
    rcases (hs i).eq_or_lt with h|h
    · simp [← h]
    · exact (he _ h).mono fun _ hn => hn.le
  obtain ⟨n,h1,h2⟩ := ((he 1 one_pos).and hall).exists
  refine ⟨(g n 1)⁻¹ • g n,?_,fun i => ?_⟩
  · simp [h1.ne']
  · exact mul_nonneg (inv_nonneg.mpr h1.le) (h2 i)

variable {m : ℕ}

noncomputable def evaluate (a : Point m) (x : Fin m → ℝ) : ℝ := ∑ i, (a i:ℝ)*x i

theorem map_slack (f : ℝ →ₗ[ℚ] ℚ) (hf : f 1 = 1) (a : Point m) (r : ℚ) (x : Fin m → ℝ) :
    f (r - evaluate a x) = r - dot a (fun i => f (x i)) := by
  have hs (c : ℚ) (z : ℝ) : f (c * z) = c * f z := by
    simpa [Rat.smul_def] using f.map_smul c z
  have hr : f (r:ℝ) = r := by simpa [hf] using hs r 1
  simp only [evaluate,dot,map_sub,hr,map_sum,hs]

theorem rational_feasible {ι : Type*} [Finite ι] (a : ι → Point m) (r : ι → ℚ)
    (x : Fin m → ℝ) (hx : ∀ i, evaluate (a i) x ≤ r i) :
    ∃ w : Point m, ∀ i, dot (a i) w ≤ r i := by
  obtain ⟨f,hf,hs⟩ := rational_signs (fun i => (r i:ℝ) - evaluate (a i) x)
    (fun i => sub_nonneg.mpr (hx i))
  refine ⟨fun j => f (x j), fun i => ?_⟩
  simpa only [map_slack f hf, sub_nonneg] using hs i

end KiwiLean.R412.Adaptive
