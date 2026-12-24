import KiwiLean.R398.CircuitStage
import KiwiLean.R398.WiredComparison

/-! A sequence of logarithmically spaced actual annular trials.
The top exterior records are sampled from the original reach laws;
no boundary data are assumed fixed a priori. Completion of the
matched submeasure produces the exact two reach marginals. -/

namespace KiwiLean.R398.Arm

open Set Real MeasureTheory ProbabilityTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

def AnnularExteriorGeometry : Prop :=
  ∀ n : ℕ, 20 ≤ n → AnnularCandidate.ExteriorEnvelope (0:Site) n

def circuitFailureFactor (p c : ℝ) : ℝ := 1 - p^2*c^3/2

theorem circuitFailureFactor_bounds {p c : ℝ} (rs : AttachmentRSW p) (search : AnnularSearchRSW c) :
    0 < circuitFailureFactor p c ∧ circuitFailureFactor p c < 1 := by
  have pp := rs.pos
  have cp := search.pos
  have hp := pow_le_one₀ (n := 2) rs.pos.le rs.le_one
  have hc := pow_le_one₀ (n := 3) search.pos.le search.le_one
  have h₀ : 0 < p^2*c^3 := by positivity
  have h₁ : p^2*c^3 ≤ 1 := by
    calc
      _ ≤ (1:ℝ)*1 := by gcongr
      _ = 1 := one_mul _
  unfold circuitFailureFactor
  exact ⟨by linarith,by linarith⟩

private theorem reachLaw_prob_of_domain {U : Set Site} (dom : Domain U)
    {L : ℝ} (hL : 0 ≤ L) : IsProbabilityMeasure (reachLaw U L) := by
  unfold reachLaw
  exact cond_isProbabilityMeasure (fun h => (reach_pos dom hL).ne' (by simp [measureReal_def,h]))

private theorem box_mono {a b : ℕ} (h : a ≤ b) : boxAround 0 a ⊆ boxAround 0 b :=
  fun _ hx => mem_boxAround_zero.mpr ((mem_boxAround_zero.mp hx).trans h)

/-- Fully adaptive finite-event coupling with an explicit exponential
failure in the number of available annular trials. -/
theorem circuit_coupling_of_trials {p c ℓ : ℝ} (rs : AttachmentRSW p) (search : AnnularSearchRSW c)
    (env : AnnularExteriorGeometry) (hℓ : 0 ≤ ℓ) {b m : ℕ}
    (hb : 5 ≤ b) (target : disk (100*ℓ) ⊆ boxAround 0 b) (refreshArea : inner ℓ ⊆ boxAround 0 b)
    {U V : Set Site} (domU : Domain U) (domV : Domain V)
    (subU : boxAround 0 (b*1024^m) ⊆ U) (subV : boxAround 0 (b*1024^m) ⊆ V) :
    ∃ pair : CircuitPair U V ℓ, pair.error ≤ (circuitFailureFactor p c)^m := by
  let L := 100*ℓ
  let A := inner ℓ
  let cut : ℕ → ℕ := fun k => b*1024^k
  let μ := reachLaw U L
  let ν := reachLaw V L
  let bad := sharedFailure A U V
  let q := circuitFailureFactor p c
  have lp : 0 ≤ L := by dsimp [L]; positivity
  have ⟨q0,q1⟩ := circuitFailureFactor_bounds rs search
  let : IsProbabilityMeasure μ := reachLaw_prob_of_domain domU lp
  let : IsProbabilityMeasure ν := reachLaw_prob_of_domain domV lp
  have mbad : MeasurableSet bad := measurable_sharedFailure domU.1 domV.1
  let P := fun k : ℕ => ExteriorLaw U L (cut k)
  let Q := fun k : ℕ => ExteriorLaw V L (cut k)
  have cut0 : b ≤ cut 0 := by simp [cut]
  have cut_mono : Monotone cut := fun i j h =>
    Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by decide : 0 < 1024) h)
  have stage (k : ℕ) (hk : k < m) {μ' ν' : Measure Config}
      (pm : IsProbabilityMeasure μ') (pn : IsProbabilityMeasure ν') (pu : P (k+1) μ') (pv : Q (k+1) ν') :
      ∃ s : RecordStep μ' ν' bad (P k) (Q k), 1-q ≤ s.matched.law.real univ := by
    let := pm
    let := pn
    let n := 4*cut k
    have hc : b ≤ cut k := cut0.trans (cut_mono (Nat.zero_le _))
    have hn : 20 ≤ n := by dsimp [n]; omega
    have he : n/4 = cut k := by dsimp [n]; omega
    have he' : 256*n = cut (k+1) := by dsimp [n,cut]; rw [pow_succ]; ring
    have hs : boxAround 0 b ⊆ boxAround 0 (n/4) := box_mono (he ▸ hc)
    have htop : boxAround 0 (256*n) ⊆ boxAround 0 (b*1024^m) :=
      box_mono (he' ▸ cut_mono hk)
    have hwU : ExteriorLaw U L (256*n) μ' := by simpa only [he'] using pu
    have hwV : ExteriorLaw V L (256*n) ν' := by simpa only [he'] using pv
    obtain ⟨s,hS⟩ := fresh_circuit_step rs search hn (env n hn) (env (256*n) (by omega))
      lp (target.trans hs) (refreshArea.trans hs) domU.1 domV.1
      (htop.trans subU) (htop.trans subV) hwU hwV
    have H : 0 ≤ p^2*c^3 := mul_nonneg (sq_nonneg p) (pow_nonneg search.pos.le 3)
    have hs' : ∃ s : RecordStep μ' ν' bad
        (ExteriorLaw U L (n/4)) (ExteriorLaw V L (n/4)), 1-q ≤ s.matched.law.real univ :=
      ⟨s,by unfold q circuitFailureFactor; linarith⟩
    let Goal := fun r : ℕ => ∃ s : RecordStep μ' ν' bad
      (ExteriorLaw U L r) (ExteriorLaw V L r), 1-q ≤ s.matched.law.real univ
    exact (congrArg Goal he).mp hs'
  obtain ⟨M,hM⟩ := exterior_initial_mixture domU.1 L (cut m)
  obtain ⟨N,hN⟩ := exterior_initial_mixture domV.1 L (cut m)
  let init : RecordStep μ ν bad (P m) (Q m) :=
    ⟨Subcouples.zero μ ν bad,M,N,by simpa only [Subcouples.zero,Measure.map_zero,zero_add] using hM,
      by simpa only [Subcouples.zero,Measure.map_zero,zero_add] using hN⟩
  have hpow : 0 ≤ 1-q^m := sub_nonneg.mpr (pow_le_one₀ q0.le q1.le)
  obtain ⟨J,hJ⟩ := init.append mbad hpow (fun i j hi hj =>
    subcouple_over_records mbad q0.le q1.le P Q stage m le_rfl
      (M.probability i hi) (N.probability j hj) (M.valid i hi) (N.valid j hj))
  have hJ' : 1-q^m ≤ J.law.real univ := by
    simpa [init,Subcouples.zero,measureReal_def] using hJ
  let law := completedCoupling μ ν J.law
  let pair : CircuitPair U V ℓ := ⟨law,completedCoupling_isProbability μ ν J.law J.left J.right,
    completedCoupling_fst μ ν J.law J.left J.right,
    completedCoupling_snd μ ν J.law J.left J.right,
    bad,mbad,fun z hz => sharedCircuit_of_notMem_sharedFailure hz⟩
  refine ⟨pair,?_⟩
  exact (completedCoupling_real_bad_le μ ν J.law J.left J.right J.null).trans (by linarith)

end
end KiwiLean.R398.Arm
