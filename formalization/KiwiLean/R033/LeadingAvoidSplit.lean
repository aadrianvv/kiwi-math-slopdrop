import KiwiLean.R033.AtomPrefactor
import KiwiLean.R033.NegativeDegree

/-! On no-root samples of full degree, the two signs are disjoint.
Use reflection of the coefficients without any assumption of symmetry. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem negative_of_strict {n : ℕ} (u : ℕ → ℝ) (nz : u n ≠ 0)
    (strict : ∀ x : ℝ, (kac (n+1) u).eval x < 0) : u ∈ negativeDegree n := by
  refine ⟨?_,strict⟩
  by_cases hn : n = 0
  · subst n
    simpa [kac_eval] using strict 0
  by_contra! h
  have hd : 0 < (kac (n+1) u).degree := Polynomial.natDegree_pos_iff_degree_pos.mp
    (by rw [kac_degree _ _ nz]; exact Nat.pos_of_ne_zero hn)
  have hc : 0 ≤ (kac (n+1) u).leadingCoeff := by
    rw [Polynomial.leadingCoeff,kac_degree _ _ nz,kac_coeff,ite_eq_left (Nat.lt_succ_self _)]
    exact h
  obtain ⟨x,hx⟩ := ((kac (n+1) u).tendsto_atTop_of_leadingCoeff_nonneg hd hc).eventually
    (eventually_ge_atTop (0:ℝ)) |>.exists
  exact (strict x).not_ge hx

theorem leadingAvoid_split {Ω : Type} (X : ℕ → Ω → ℝ) (k : ℕ) :
    leadingAvoid X k = ((fun ω i => X i ω) ⁻¹' negativeDegree (2*k)) ∪
      ((fun ω i => -X i ω) ⁻¹' negativeDegree (2*k)) := by
  ext ω
  let u := fun i => X i ω
  let v := fun i => -X i ω
  have flip (x : ℝ) : (kac (2*k+1) v).eval x = -(kac (2*k+1) u).eval x := by
    simp only [u,v,kac_eval,neg_mul,Finset.sum_neg_distrib]
  change (u (2*k) ≠ 0 ∧ Avoid (kac (2*k+1) u)) ↔
    u ∈ negativeDegree (2*k) ∨ v ∈ negativeDegree (2*k)
  constructor
  · rintro ⟨nz,h⟩
    rcases (avoid_sign _).mp h with h|h
    · exact Or.inr (negative_of_strict v (neg_ne_zero.mpr nz) fun x => by
        rw [flip]; exact neg_neg_of_pos (h x))
    exact Or.inl (negative_of_strict u nz h)
  rintro (h|h)
  · exact ⟨h.1.ne,fun x => (h.2 x).ne⟩
  refine ⟨neg_ne_zero.mp h.1.ne,fun x => ?_⟩
  have neg := h.2 x
  rw [flip] at neg
  exact (neg_lt_zero.mp neg).ne'

#print axioms leadingAvoid_split
end KiwiLean.R033
