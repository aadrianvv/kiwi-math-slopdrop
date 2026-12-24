import KiwiLean.R033.WindowExcisionRate
/-! Restoring a deleted interval to an arbitrary physical observation set,
including when it deletes the entire set. No restriction is imposed on the
reference process outside the observation set. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal
theorem window_restore (L:PathLaw stationary) {a b:ℝ} (ha:0≤a)(hab:a<b) (Q:PathLaw (windowKernel a b))
    (S:Set ℝ) (u T:ℝ) (ht:0≤T) {k:ℝ→ℝ} (ck:Continuous k) (hk:∀t∈S,0≤k t):
    Q.μ.real (below Q.X (S\Icc u (u+T)) k)*survival L.samples L.μ T ≤ Q.μ.real (below Q.X S k):=by
  let I:=Icc u (u+T)
  have incl:below Q.X (S\I) k ∩ below Q.X I (fun _=>0) ⊆ below Q.X S k:=by
    intro w h t tS
    by_cases q:t∈I
    · exact (h.2 t q).trans (hk t tS)
    · exact h.1 t ⟨tS,q⟩
  rcases (S\I).eq_empty_or_nonempty with h|h
  · have eq:below Q.X (S\I) k=univ:=by rw [h];ext w;simp [below]
    change Q.μ.real (below Q.X (S\I) k)*_≤_
    rw [eq,probReal_univ,one_mul]
    apply (window_interval_lower L ha hab Q u ht).trans (measureReal_mono ?_)
    intro w hw
    exact incl ⟨by rw [eq];trivial,hw⟩
  · exact (kac_window_excision L ha hab Q u ht (S\I) h ck (c:=fun _=>0) (fun _ _=>le_rfl)).trans (measureReal_mono incl)
#print axioms window_restore
end KiwiLean.R033
