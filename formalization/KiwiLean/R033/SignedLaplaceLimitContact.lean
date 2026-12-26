import KiwiLean.R033.SignedLaplaceNull
import KiwiLean.R033.SignedLaplaceContact

/-! No boundary mass for an arbitrary compact moving threshold under
the continued terminal limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def NoSignedContact (Q : ProbabilityMeasure C(ℝ,ℝ)) : Prop :=
  ∀ {R : ℝ}, 0 ≤ R → ∀ u : C(ℝ,ℝ), (Q : Measure C(ℝ,ℝ)) (compactSignedContact R u) = 0

theorem WindowHistories.signed_contact {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {l : ℕ → ℝ}
    {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ} (p : WindowHistories F P 0 l K g)
    {f : ℝ → ℝ} (cf : Continuous f) (fp : ∀ t ∈ Iic 0, 0 ≤ f t)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r))
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ))
    (inv : ReverseInvariant μ (reverseProposals F 0) 0 f) :
    NoSignedContact (μ.map (reverseSignedAt 0)) := by
  intro R rp u
  apply (p.tilt (le_refl 1)).signed_null cf fp agree weak inv (compactSignedContact_meas R u)
  intro v
  apply measure_mono_null _ (freshSigned_contact_null F rp (u-v))
  intro z hz
  constructor
  · intro x hx
    rw [ContinuousMap.sub_apply]
    exact le_sub_iff_add_le.mpr (hz.1 x hx)
  intro h
  exact hz.2 fun x hx => lt_sub_iff_add_lt.mp (h x hx)

theorem NoSignedContact.frontier_null {Q : ProbabilityMeasure C(ℝ,ℝ)}
    (null : NoSignedContact Q) {R : ℝ} (rp : 0 ≤ R) (u : C(ℝ,ℝ)) :
    (Q : Measure C(ℝ,ℝ)) (frontier (terminalTest 0 R u)) = 0 := by
  have closed : IsClosed (terminalTest 0 R u) := by
    simp only [terminalTest,ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  apply measure_mono_null _ (null rp u)
  intro z hz
  refine ⟨closed.closure_eq ▸ hz.1,fun h => hz.2 ?_⟩
  have incl : {y : C(ℝ,ℝ) | ∀ w ∈ Icc 0 R, y w < u w} ⊆ terminalTest 0 R u := by
    intro y hy x hx; exact (hy x hx).le
  exact interior_maximal incl (compactSignedStrict_open R u) h

#print axioms WindowHistories.signed_contact
end KiwiLean.R033
