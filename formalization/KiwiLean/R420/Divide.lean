module

public import KiwiLean.R420.Prolong
public import KiwiLean.R420.Primitive

/-! # Descending a divisible quadratic to degree one

Suppose y c = ℓ G(c) and the vertex products of G admit exchange.
Prolongation gives a family one degree lower with the same properties.
At degree zero, evaluate at one. -/
public section
noncomputable section
namespace KiwiLean.R420.Natural
open P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V K : Type*} [Field K] [CharZero K] [Fintype V] {d k r : ℕ}
    {Δ : P26a.FaceRing.Complex V} {θ : Fin d → V → K}
    {tr : Canonical.Ring Δ θ →ₗ[K] K}
    [FiniteDimensional K (Canonical.Ring Δ θ)]

local notation "A" => Canonical.Ring Δ θ
local notation "U" => linear Δ θ
local notation "v" => vertex Δ θ

theorem divide (soc : Socle U d tr) (cut : Bounded Δ r)
    (bound : k+r < d) (lt : k+2 < d)
    {l y : A} (hl : l ∈ U) (hy : y ∈ U^2)
    (G : A → A)
    (deg : ∀ c ∈ U^k, G c ∈ U^(k+1))
    (rep : ∀ c ∈ U^k, l * G c = y * c)
    (sym : ∀ n : ℕ, k = n+1 → ∀ c ∈ U^n, ∀ i j, v i * G (v j * c) = v j * G (v i * c)) :
    ∃ z ∈ U, l * z = y := by
  classical
  have vm (i : V) : v i ∈ U := Submodule.subset_span (Set.mem_range_self i)
  induction k generalizing G with
  | zero =>
    have one : (1:A) ∈ U^0 := by rw [pow_zero U]; exact Submodule.one_le.mp le_rfl
    refine ⟨G 1,?_,by rw [rep 1 one,mul_one]⟩
    simpa only [pow_one U] using deg 1 one
  | succ k ih =>
    have step (c : A) : ∃ t : A, c ∈ U^k →
        t ∈ U^(k+1) ∧ ∀ i, G (v i * c) = v i * t := by
      by_cases hc : c ∈ U^k
      · obtain ⟨t,ht,e⟩ := prolong soc (fun i => G (v i * c))
          (fun i => deg _ (up (vm i) hc)) (sym k rfl c hc) cut bound (by omega)
        exact ⟨t,fun _ => ⟨ht,e⟩⟩
      exact ⟨0,fun h => (hc h).elim⟩
    choose H good using step
    apply ih (by omega) (by omega) H (fun c h => (good c h).1)
    · intro c hc
      apply sub_eq_zero.mp
      apply soc.lower (k+2) (by omega)
      · apply Submodule.sub_mem _ (up hl (good c hc).1)
        rw [show k+2 = 2+k by omega,pow_add U]
        exact Submodule.mul_mem_mul hy hc
      apply on_vertices
      intro i
      rw [mul_sub,mul_left_comm _ l,← (good c hc).2 i,rep _ (up (vm i) hc),
        mul_left_comm _ y,sub_self]
    intro n e c hc i j
    subst k
    rw [← (good _ (up (vm j) hc)).2 i,← (good _ (up (vm i) hc)).2 j,mul_left_comm]

#print axioms divide
end KiwiLean.R420.Natural
