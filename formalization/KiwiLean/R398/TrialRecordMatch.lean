import KiwiLean.R398.TrialOverlap
import KiwiLean.R398.LabeledSubcoupling

/-! A genuinely coupled common-circuit trial conditional on two
arbitrary positive exterior records with enclosing open circuits.
The label masses of the successful subcoupling are explicit on both
sides, so the residual law does not disclose any unrevealed colors. -/

namespace KiwiLean.R398.Arm

open Set Real MeasureTheory ProbabilityTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

def trialWeight {n : ℕ} (p L : ℝ) (C : AnnularCandidate (0:Site) n) : ℝ≥0∞ :=
  ENNReal.ofReal (p^2 * trialReference L n C)

def trialBad (n : ℕ) (U V : Set Site) : Set (Config×Config) :=
  (⋃ C : AnnularCandidate (0:Site) n, fixedCircuitSuccess C.val U V)ᶜ

theorem measurable_trialBad (n : ℕ) {U V : Set Site} (fU : U.Finite) (fV : V.Finite) :
    MeasurableSet (trialBad n U V) :=
  (MeasurableSet.iUnion (fun C : AnnularCandidate (0:Site) n =>
    measurableSet_fixedCircuitSuccess C.val fU fV)).compl

theorem sharedCircuit_of_notMem_trialBad {n : ℕ} {U V A : Set Site}
    (hn : 20 ≤ n) (sub : A ⊆ boxAround 0 (n/4)) {x : Config×Config}
    (h : x ∉ trialBad n U V) : SharedCircuit A U V x.1 x.2 := by
  obtain ⟨C,hC⟩ := mem_iUnion.mp (notMem_compl_iff.mp h)
  exact sharedCircuit_of_fixedCircuitSuccess (sub.trans (C.inner_box_inside hn)) hC

private theorem enclosure_sub {n : ℕ} (hn : 1 ≤ n) (Γ : AnnularCandidate (0:Site) (256*n)) :
    boxAround 0 n ⊆ Γ.inside := by
  exact fun x hx => Γ.inner_box_inside (by omega)
    (mem_boxAround_zero.mpr ((mem_boxAround_zero.mp hx).trans (by omega)))

private theorem trial_inter_pos {U : Set Site} (fU : U.Finite) {L : ℝ}
    {E T : Set Config} (mE : MeasurableSet E)
    (h : ((reachLaw U L)[|E]) T ≠ 0) : siteLaw critical (reach U L ∩ (E ∩ T)) ≠ 0 := by
  rw [reachLaw,cond_cond_eq_cond_inter (reach_measurable fU L) mE,
    cond_apply ((reach_measurable fU L).inter mE),inter_assoc] at h
  exact (mul_ne_zero_iff.mp h).2

private theorem reach_cond_prob {U : Set Site} (fU : U.Finite) {L : ℝ}
    {E : Set Config} (mE : MeasurableSet E)
    (h : siteLaw critical (reach U L ∩ E) ≠ 0) : IsProbabilityMeasure ((reachLaw U L)[|E]) := by
  rw [reachLaw,cond_cond_eq_cond_inter (reach_measurable fU L) mE]
  exact cond_isProbabilityMeasure h

theorem trialWeight_mass {p L c : ℝ} {n : ℕ} (hL : 0 ≤ L)
    (hc : c ≤ (siteLaw critical).real (trialSuccess n)) :
    ENNReal.ofReal (p^2*c) ≤ ∑ C : AnnularCandidate (0:Site) n, trialWeight p L C := by
  unfold trialWeight
  rw [← ENNReal.ofReal_sum_of_nonneg (fun C _ =>
    mul_nonneg (sq_nonneg p) (trialReference_nonneg L n C)),← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (trialReference_mass hL hc) (sq_nonneg p))

/-- The subcoupling of the two literal reach laws, conditioned on
outside records, puts common mass `p² λ(C)` on each actual selected
trial circuit C. Both projections on these successful labels are
given by normalized restrictions of the corresponding reach law. -/
theorem trialRecord_match {p L : ℝ} (rs : AttachmentRSW p) (hLp : 0 ≤ L)
    {n : ℕ} (hn : 20 ≤ n) (env : AnnularCandidate.ExteriorEnvelope (0:Site) n)
    (hL : disk L ⊆ boxAround 0 (n/4))
    {U V : Set Site} (fU : U.Finite) (fV : V.Finite)
    (Γ Θ : AnnularCandidate (0:Site) (256*n)) (sU : Γ.inside ⊆ U) (sV : Θ.inside ⊆ V)
    {E F : Set Config} (lE : SiteLocal Γ.insideᶜ E) (lF : SiteLocal Θ.insideᶜ F)
    (mE : MeasurableSet E) (mF : MeasurableSet F)
    (wE : ∀ ω ∈ E, Γ.boundary ⊆ openSites ω) (wF : ∀ ω ∈ F, Θ.boundary ⊆ openSites ω)
    (pE : siteLaw critical (reach U L ∩ E) ≠ 0) (pF : siteLaw critical (reach V L ∩ F) ≠ 0) :
    ∃ J : Measure (Config×Config), IsFiniteMeasure J ∧
      J.map Prod.fst ≤ (reachLaw U L)[|E] ∧ J.map Prod.snd ≤ (reachLaw V L)[|F] ∧
      J (trialBad n U V) = 0 ∧ J univ = (∑ C : AnnularCandidate (0:Site) n, trialWeight p L C) ∧
      J.map Prod.fst = Measure.sum (fun C : AnnularCandidate (0:Site) n =>
        trialWeight p L C • ((reachLaw U L)[|E][|trialLabel C])) ∧
      J.map Prod.snd = Measure.sum (fun C : AnnularCandidate (0:Site) n =>
        trialWeight p L C • ((reachLaw V L)[|F][|trialLabel C])) := by
  have hn' : 1 ≤ n := by omega
  have subn : boxAround 0 (n/4) ⊆ boxAround 0 n :=
    fun _ hx => mem_boxAround_zero.mpr ((mem_boxAround_zero.mp hx).trans (by omega))
  let : IsFiniteMeasure (reachLaw U L) := by unfold reachLaw; infer_instance
  let : IsFiniteMeasure (reachLaw V L) := by unfold reachLaw; infer_instance
  let μ := (reachLaw U L)[|E]
  let ν := (reachLaw V L)[|F]
  let : IsProbabilityMeasure μ := reach_cond_prob fU mE pE
  let : IsProbabilityMeasure ν := reach_cond_prob fV mF pF
  have mC (C : AnnularCandidate (0:Site) n) : MeasurableSet (trialLabel C) :=
    (trialLabel_box_local C).measurableSet (finite_boxAround _ _)
  have dC : Pairwise (Function.onFun Disjoint (trialLabel (n := n))) := by
    intro C D ne
    rw [Function.onFun,Set.disjoint_left]
    intro ω hC hD
    exact ne (Option.some.inj (hC.symm.trans hD))
  have wA (C : AnnularCandidate (0:Site) n) : trialWeight p L C ≤ μ (trialLabel C) :=
    (ENNReal.ofReal_le_ofReal (trialReference_le_exterior_record rs hLp hn' (hL.trans subn)
      fU Γ sU lE mE wE pE C)).trans_eq (ENNReal.ofReal_toReal (measure_ne_top μ _))
  have wB (C : AnnularCandidate (0:Site) n) : trialWeight p L C ≤ ν (trialLabel C) :=
    (ENNReal.ofReal_le_ofReal (trialReference_le_exterior_record rs hLp hn' (hL.trans subn)
      fV Θ sV lF mF wF pF C)).trans_eq (ENNReal.ofReal_toReal (measure_ne_top ν _))
  refine matchedLabel_subcoupling μ ν trialLabel trialLabel mC mC dC dC (trialWeight p L)
    wA wB _ (measurable_trialBad n fU fV) ?_
  intro C hw
  have s1 : C.inside ⊆ Γ.inside := C.inside_subset_box.trans (enclosure_sub hn' Γ)
  have s2 : C.inside ⊆ Θ.inside := C.inside_subset_box.trans (enclosure_sub hn' Θ)
  have es1 : Γ.insideᶜ ⊆ C.insideᶜ := compl_subset_compl.mpr s1
  have es2 : Θ.insideᶜ ⊆ C.insideᶜ := compl_subset_compl.mpr s2
  have locC : SiteLocal C.insideᶜ (trialLabel C) := selectedCircuit_local env C
  have ws (ω : Config) (hω : ω ∈ trialLabel C) : C.val.vertices ⊆ openSites ω :=
    (AnnularCandidate.select_some_spec hω).1
  have p1 := trial_inter_pos fU mE (ne_of_gt ((pos_iff_ne_zero.mpr hw).trans_le (wA C)))
  have p2 := trial_inter_pos fV mF (ne_of_gt ((pos_iff_ne_zero.mpr hw).trans_le (wB C)))
  obtain ⟨Q,hQ,hq1,hq2,hgood⟩ := conditional_record_coupling fU fV C.property.1
    (s1.trans sU) (s2.trans sV) (hL.trans (C.inner_box_inside hn))
    (by simpa only [union_self] using (lE.mono es1).inter locC)
    (by simpa only [union_self] using (lF.mono es2).inter locC) (mE.inter (mC C)) (mF.inter (mC C))
    (fun ω hω => ws ω hω.2) (fun ω hω => ws ω hω.2) p1 p2
  refine ⟨Q,hQ,?_,?_,?_⟩
  · exact (cond_cond_eq_cond_inter mE (mC C) (reachLaw U L)) ▸ hq1
  · exact (cond_cond_eq_cond_inter mF (mC C) (reachLaw V L)) ▸ hq2
  · have hs : trialBad n U V ⊆ (fixedCircuitSuccess C.val U V)ᶜ :=
      compl_subset_compl.mpr (subset_iUnion (fun D : AnnularCandidate (0:Site) n =>
        fixedCircuitSuccess D.val U V) C)
    exact le_antisymm ((measure_mono hs).trans_eq hgood) bot_le

end
end KiwiLean.R398.Arm
