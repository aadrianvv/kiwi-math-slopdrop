import KiwiLean.P5e.Oscillation
import KiwiLean.P5e.RegularPaths

/-! Simultaneous regularity with explicit sets of depths. A regular
parent has bounded normalized projection and each outside piece agrees
up to translation with a path passing both planar tests. -/
namespace KiwiLean.P5e.Pieces
open MeasureTheory ProbabilityTheory KiwiLean.P5d Real Filter Finset
open scoped Classical
noncomputable section

variable {N d : ℕ} (A : VectorD d →L[ℝ] Plane)

def node (hn : 0 < N) : (ℕ → Fin N) → WalkPath d → ℕ → WalkPath d
  | _, f, 0 => f
  | u, f, j+1 => node hn (fun i ↦ u (i+1)) (segment hn (u 0) f) j

def passes (S : Set (WalkPath d)) (f : WalkPath d) (i : Fin N) :=
  ∃ g ∉ S, Preserves i f g

def ordinary (S : Set (WalkPath d)) (M : ℝ) (f : WalkPath d) (i : Fin N) :=
  mag A f ≤ M ∧ passes S f i

def exceptional (hn : 0 < N) (S : Set (WalkPath d)) (M : ℝ)
    (u : ℕ → Fin N) (f : WalkPath d) (n : ℕ) :=
  (range n).filter fun j ↦ ¬ ordinary A S M (node hn u f j) (u j)

theorem weighted_depths (hn : 0 < N) (S : Set (WalkPath d)) (M : ℝ) (hm : 0 ≤ M)
    (f : WalkPath d) (u : ℕ → Fin N) {n k : ℕ} (ha : admits hn S f n k) :
    M * (exceptional A hn S M u f n).card ≤ M*k + totalMag A hn u f n := by
  have hw (i : Fin N) (g : WalkPath d) :
      M * (if ¬ ordinary A S M g i then (1:ℝ) else 0) ≤
        (if passes S g i then 0 else M) + mag A g := by
    have hg := mag_nonneg A g
    by_cases h : passes S g i
    · by_cases h' : mag A g ≤ M
      · simp [ordinary,h,h',hg]
      · simp [ordinary,h,h',(not_le.mp h').le]
    · simp [ordinary,h,hg]
  have hs : M * (exceptional A hn S M u f n).card =
      M * (∑ j ∈ range n, if ¬ ordinary A S M (node hn u f j) (u j) then (1:ℝ) else 0) := by
    simp only [exceptional,sum_boole]
  rw [hs]
  clear hs
  induction n generalizing f u k with
  | zero =>
    simp only [range_zero,sum_empty,mul_zero,totalMag]
    exact add_nonneg (mul_nonneg hm (Nat.cast_nonneg _)) (mag_nonneg _ _)
  | succ n ih =>
    rw [admits] at ha
    rw [sum_range_succ',mul_add,totalMag]
    simp only [node]
    have hh := hw (u 0) f
    rcases ha (u 0) with ⟨hp,he⟩ | ⟨hk,he⟩
    · rw [ite_eq_left (show passes S f (u 0) from hp)] at hh
      exact (add_le_add (ih _ (fun j ↦ u (j+1)) he) hh).trans_eq (by ring)
    · have h₀ : (if passes S f (u 0) then 0 else M) ≤ M := by split; exact hm; exact le_rfl
      have ht := ih _ (fun j ↦ u (j+1)) he
      rw [Nat.cast_sub hk,Nat.cast_one] at ht
      exact (add_le_add ht (hh.trans (add_le_add h₀ le_rfl))).trans_eq (by ring)

theorem regular_lineage {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}
    (H : BrownianMesh X μ B)
    (h : (B : Measure (WalkPath d)).map (endpoint A) = planar 1) :
    ∀ᶠ R : ℕ in atTop, ∃ (hr : 0 < R^2) (ε M : ℝ), 0 < ε ∧ 0 < M ∧
      ∀ᵐ f ∂(B : Measure (WalkPath d)), ∀ᶠ n in atTop, ∀ u : ℕ → Fin (R^2),
        10 * (exceptional A hr {g | badParent R ε (project A g)} M u f n).card ≤ n := by
  filter_upwards [parent_regular A H h,eventually_ge_atTop 2] with R hh hr
  obtain ⟨hn,ε,hε,ha⟩ := hh
  have hs : 4 ≤ R^2 := by nlinarith
  obtain ⟨K,hK,hw⟩ := uniform_oscillation A H hn hs h
  refine ⟨hn,ε,20*K,hε,by positivity,?_⟩
  filter_upwards [ha,hw] with f hf hf'
  filter_upwards [hf,hf'] with n he ht
  intro u
  have h₁ := weighted_depths A hn _ (20*K) (by positivity) f u he
  have h₂ : (20:ℝ)*((n/20:ℕ):ℝ) ≤ n := by
    exact_mod_cast (show 20*(n/20) ≤ n by omega)
  suffices hh : 10*((exceptional A hn {g | badParent R ε (project A g)} (20*K) u f n).card:ℝ) ≤ n by
    exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < K by positivity)
  linarith only [h₁,ht u,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) K)]

#print axioms regular_lineage
end
end KiwiLean.P5e.Pieces