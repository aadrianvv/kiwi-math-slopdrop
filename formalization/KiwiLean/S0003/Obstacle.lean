import KiwiLean.S0003.SpectralComparison

/-! The capacity with trace exactly one equals the capacity with trace
at least one. The local input is the upper truncation property of
a Dirichlet form, including its effect on the mean. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Rayleigh

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (Q : Form F) (K : Submodule ℝ F)

structure Trace where
  positive : F → Prop
  zero : ∀ f ∈ K, positive f
  scale : ∀ f, positive f → ∀ t : ℝ, 0 ≤ t → positive (t • f)
  truncate : ∀ f, positive (f - Q.one) →
    ∃ v, Q.one - v ∈ K ∧ Q.mean v ≤ Q.mean f ∧ Q.energy v ≤ Q.energy f

variable {Q K} (T : Trace Q K)

def obstacle := sInf {y : ℝ | ∃ f, T.positive (f - Q.one) ∧ Q.mean f = 0 ∧ Q.energy f = y}

lemma obstacle_bound (h : admissible Q K) {f : F}
    (above : T.positive (f - Q.one)) (m : Q.mean f = 0) : capacity Q K ≤ Q.energy f := by
  obtain ⟨v,hv,mv,b⟩ := T.truncate f above
  have B := capacity_test Q K hv
  rw [map_sub,Q.normalized,Q.shift] at B
  have L : 1 ≤ (1 - Q.mean v)^2 := by nlinarith
  exact (le_mul_of_one_le_right (capacity_nonneg Q K h) L).trans (B.trans b)

theorem obstacle_eq (h : admissible Q K) : obstacle T = capacity Q K := by
  have above (v : F) (hv : Q.one - v ∈ K) : T.positive (v - Q.one) :=
    T.zero _ (by rw [← neg_sub];exact K.neg_mem hv)
  obtain ⟨v,hv,mv⟩ := h
  apply le_antisymm
  · refine le_csInf ⟨Q.energy v,v,hv,mv,rfl⟩ ?_
    rintro _ ⟨f,hf,m,rfl⟩
    refine csInf_le ⟨0,?_⟩ ⟨f,above f hf,m,rfl⟩
    rintro _ ⟨g,_,_,rfl⟩
    exact Q.nn g
  refine le_csInf ⟨Q.energy v,v,above v hv,mv,rfl⟩ ?_
  rintro _ ⟨f,hf,m,rfl⟩
  exact obstacle_bound T ⟨v,hv,mv⟩ hf m

end KiwiLean.S0003.Rayleigh
