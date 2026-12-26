import KiwiLean.R033.SignedMarginPrice
import KiwiLean.R033.SignedTerminalWall

/-! Strict negativity on the entire large end has positive probability
under the limiting zero-wall law, with one price valid for every compact
frequency interval, both signs and both coefficient orderings. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def fullTerminalStrict : Set TerminalFour := {z | ∀ rev sg : Bool, ∀ w : ℝ, 0 ≤ w →
    terminalJoined 2 rev sg z w < 0}

theorem fullTerminalStrict_meas : MeasurableSet fullTerminalStrict := by
  let L : TerminalFour → TerminalState := Prod.mk (2,0)
  have E : fullTerminalStrict =
      ⋂ n : ℕ, L ⁻¹' interior (compactTerminalEvent n) := by
    ext z
    constructor
    · intro hz
      exact mem_iInter.mpr fun n => compactTerminalEvent_interior n (L z)
        (fun rev sg w hw => hz rev sg w hw.1)
    intro hz rev sg w wp
    obtain ⟨n,hn⟩ := exists_nat_ge w
    have H : L z ∈ interior (compactTerminalEvent n) := mem_iInter.mp hz n
    have mem : ∀ᶠ b : ℝ in 𝓝 0, ((2,b),z) ∈ compactTerminalEvent n :=
      (show Continuous (fun b : ℝ => (((2:ℝ),b),z)) by fun_prop).continuousAt
        (mem_interior_iff_mem_nhds.mp H)
    obtain ⟨b,hb,hb'⟩ := ((mem.filter_mono (nhdsWithin_le_nhds (s:=Iio (0:ℝ)))).and
      self_mem_nhdsWithin).exists
    exact (hb rev sg w ⟨wp,hn⟩).trans_lt hb'
  rw [E]
  exact MeasurableSet.iInter fun n => (isOpen_interior.preimage
    (show Continuous L by unfold L; fun_prop)).measurableSet

theorem signed_margin_full :
    (signedMargin ×ˢ signedMargin) ×ˢ (signedMargin ×ˢ signedMargin) ⊆ fullTerminalStrict := by
  intro z hz rev sg w wp
  have E : terminalInputs rev sg z ∈ signedMargin ×ˢ signedMargin := by
    cases rev <;> cases sg
    · exact ⟨hz.1.1,hz.2.1⟩
    · exact ⟨hz.1.2,hz.2.2⟩
    · exact ⟨hz.2.1,hz.1.1⟩
    exact ⟨hz.2.2,hz.1.2⟩
  let v := terminalInputs rev sg z
  change v.1 w + terminalReflect 2 v.2 w < 0
  apply neg_of_mul_neg_right _ (by positivity : 0 ≤ 1+w)
  rw [mul_add]
  exact (add_le_add (E.1 w wp).1 (E.2 w wp).2).trans_lt (by norm_num)

variable {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}
    {μ : ProbabilityMeasure ReverseHistory}

theorem WindowHistories.terminal_strict (p : WindowHistories F P 0 l K g)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) (fun _ => 0) (Ici r))
    (weak : Tendsto P atTop (𝓝 μ))
    (inv : ReverseInvariant μ (reverseProposals F 0) 0 (fun _ => 0)) :
    0 < (signedFourLaw μ : Measure TerminalFour).real fullTerminalStrict := by
  let Q : Measure C(ℝ,ℝ) := μ.map (reverseSignedAt 0)
  have pos := (p.tilt (le_refl 1)).signed_margin agree weak inv
  refine lt_of_lt_of_le ?_ (measureReal_mono signed_margin_full)
  change 0 < ((Q.prod Q).prod (Q.prod Q)).real _
  rw [measureReal_prod_prod,measureReal_prod_prod]
  exact mul_pos (mul_pos pos pos) (mul_pos pos pos)

theorem WindowHistories.terminal_floor (p : WindowHistories F P 0 l K g)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) (fun _ => 0) (Ici r))
    (weak : Tendsto P atTop (𝓝 μ))
    (inv : ReverseInvariant μ (reverseProposals F 0) 0 (fun _ => 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, c ≤ (signedFourLaw μ : Measure TerminalFour).real
      (compactTerminalTest R 2 0) := by
  refine ⟨_,p.terminal_strict agree weak inv,fun R => measureReal_mono ?_⟩
  exact fun _ h rev sg w hw => (h rev sg w hw.1).le

#print axioms WindowHistories.terminal_strict
#print axioms WindowHistories.terminal_floor
end KiwiLean.R033
