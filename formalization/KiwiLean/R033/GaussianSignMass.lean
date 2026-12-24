import KiwiLean.R033.GaussianGlobalGluing
import KiwiLean.R033.GaussianTransforms
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Set KiwiLean.P4b.Gauss
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
def lowMass (μ:Measure Ω) (a:ℕ→Ω→ℝ) (d:ℕ) (s:Set ℝ):ℝ:=
  μ.real (below (physical a d) s 0)
theorem lowMass_empty (d:ℕ):lowMass μ a d ∅=1:=by
  have E:below (physical a d) ∅ 0=univ:=by ext ω;simp [below]
  simp only [lowMass,E,probReal_univ]

theorem lowMass_union (h:NormalCoeffs a μ) {d:ℕ} (od:Odd d) (s t:Set ℝ):
    lowMass μ a d s*lowMass μ a d t ≤ lowMass μ a d (s∪t):=by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [lowMass_empty,one_mul,empty_union]
  rcases t.eq_empty_or_nonempty with rfl|ht
  · rw [lowMass_empty,mul_one,union_empty]
  have H:=gaussian_kac_block_gluing (a:=a) od h.meas h.indep h.gauss h.centered h.unitVar hs ht
    (continuous_const (y:=(0:ℝ))) (continuous_const (y:=(0:ℝ)))
  apply H.trans_eq
  apply congrArg μ.real
  ext ω; constructor
  · intro h x hx;exact hx.elim (h.1 x) (h.2 x)
  · intro h;exact ⟨fun x hx=>h x (Or.inl hx),fun x hx=>h x (Or.inr hx)⟩

omit [IsProbabilityMeasure μ] in
theorem lowMass_univ (d:ℕ):lowMass μ a d univ = μ.real {ω|∀x,(kac d (fun j=>a j ω)).eval x≤0}:=by
  apply congrArg μ.real
  ext ω; constructor
  · intro h x;exact h x (mem_univ x)
  · intro h x _;exact h x

#print axioms lowMass_union
end KiwiLean.R033
