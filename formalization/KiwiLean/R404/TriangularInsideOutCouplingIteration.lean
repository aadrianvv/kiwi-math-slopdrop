import KiwiLean.R404.TriangularInsideOutRecordStep

/-! R404 PROOF §3: genuinely iterate the verified inside-out block
on exact finer box records. The output is a full coupling of the
actual point- and disk-source conditional site laws, with probability
at most (1-gain)^N of no common circuit and exterior. All scale-wise
percolation inputs remain ordinary raw RSW and arm comparisons. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter KiwiLean.R398
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

def insideOutSuccess (c : Site) (W : ℕ) : Set (Config × Config) :=
  ⋃ t : {t : ℕ // t ≤ W}, trialPairSuccess c t.val

theorem measurableSet_insideOutSuccess (c : Site) (W : ℕ) :
    MeasurableSet (insideOutSuccess c W) :=
  MeasurableSet.iUnion fun _ => trialPairSuccess_measurable c _

theorem trialPairSuccess_subset_insideOutSuccess {c : Site} {W t : ℕ} (ht : t ≤ W) :
    trialPairSuccess c t ⊆ insideOutSuccess c W := subset_iUnion (fun r : {r : ℕ // r ≤ W} => trialPairSuccess c r.val) ⟨t,ht⟩

/-- All premises for a sequence of literal blocks. These premises
are unconditioned RSW, fixed-factor arm comparison, and scale
containment only; successful labels and residual laws are proved
by the preceding native block theorem. -/
structure InsideOutLadder (p : Set.Icc (0 : ℝ) 1) (R : ℝ) (z : PhysicalPlane) (b : ℝ)
    (c : Site) (N W : ℕ) (qS qT K : ℝ≥0) where
  radius : ℕ → ℕ
  search : ℕ → ℕ
  reference : ℕ → ℝ
  mono : Monotone radius
  search_large : ∀ k < N, 20 ≤ search k
  history_smaller : ∀ k < N, radius k ≤ search k / 4
  trial_larger : ∀ k < N, search k+1 ≤ radius (k+1) / 4
  cap : ∀ k < N, radius (k+1) ≤ W
  reference_small : ∀ k < N, reference k < b
  reference_inside : ∀ k < N, locatedDisk R z (reference k) ⊆ boxAround c (radius k)
  reference_pos : ∀ k < N, siteLaw p (locatedDiskArm R z (reference k) b) ≠ 0
  arm_ratio : ∀ k < N,
    siteLaw p {ω | OpenBetween ω (boxAround c ((search k+1)+1)) (locatedExterior R z b)} ≤
      (K : ℝ≥0∞) * siteLaw p (locatedDiskArm R z (reference k) b)
  search_rsw : ∀ k < N, (qS : ℝ) ≤ (siteLaw p).real (openSurroundingCircuit c (search k))
  trial_rsw : ∀ k < N, (qT : ℝ≥0∞) ≤ siteLaw p (openSurroundingCircuit c (radius (k+1)))

def insideOutGain (qS qT K : ℝ≥0) : ℝ := (qS:ℝ)*(qS:ℝ)*((K:ℝ)⁻¹*(qT:ℝ))

private theorem initialInsideRecordMixture (p : Set.Icc (0 : ℝ) 1) {E : Set Config}
    (hE : MeasurableSet E) (c : Site) (u : ℕ) :
    ∃ B : RecordMixture (InsideRecordLaw p E c u), B.combine = (siteLaw p)[|E] := by
  let μ := (siteLaw p)[|E]
  let S := boxAround c u
  let _ : Fintype S := (finite_boxAround c u).fintype
  let _ : Fintype (S → Bool) := Fintype.ofFinite _
  let A := colorRecordAtom S
  have hp (d : S → Bool) (hd : μ (A d) ≠ 0) : siteLaw p (E∩A d) ≠ 0 := by
    change ((siteLaw p)[|E]) (A d) ≠ 0 at hd
    rw [cond_apply hE] at hd
    exact (mul_ne_zero_iff.mp hd).2
  let B : RecordMixture (InsideRecordLaw p E c u) :=
    ⟨S → Bool,inferInstance,fun d => μ (A d),fun d => μ[|A d],
      fun d hd => cond_isProbabilityMeasure hd,
      fun d hd => ⟨d,hp d hd,cond_cond_eq_cond_inter hE (measurableSet_colorRecordAtom S d) _⟩⟩
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun ω ha hb => hab ((Set.mem_singleton_iff.mp ha).symm.trans (Set.mem_singleton_iff.mp hb))
  have hAll : (⋃ a, A a) = univ := by
    ext ω
    simp only [mem_iUnion,mem_univ,iff_true]
    exact ⟨readColors S ω,rfl⟩
  refine ⟨B,?_⟩
  change Measure.sum (fun d => μ (A d) • (μ[|A d])) = μ
  simp_rw [mass_cond_eq_restrict]
  rw [← Measure.restrict_iUnion hd (measurableSet_colorRecordAtom S),hAll,Measure.restrict_univ]

/-- Iteration of all actual blocks: both original arm-conditioned
marginals are exact. A successful pair has a common contour inside
the prescribed cap and identical exterior colors. -/
theorem insideOut_coupling_over_ladder (p : Set.Icc (0 : ℝ) 1) {R b : ℝ} (hR : 0 < R)
    (z : PhysicalPlane) (c : Site) {N W : ℕ} {qS qT K : ℝ≥0}
    (hS : qS ≤ 1) (hT : qT ≤ 1) (hK : 1 ≤ K)
    (J : InsideOutLadder p R z b c N W qS qT K)
    {A B : Set Site} (hA : A ⊆ boxAround c (J.radius 0)) (hB : B ⊆ boxAround c (J.radius 0))
    (hF : Disjoint (locatedExterior R z b) (boxAround c W))
    {U V : Set Site} (hU : U.Finite) (hV : V.Finite)
    (hReadA : ReadsColors U {ω | OpenBetween ω A (locatedExterior R z b)})
    (hReadB : ReadsColors V {ω | OpenBetween ω B (locatedExterior R z b)})
    (hPosA : siteLaw p {ω | OpenBetween ω A (locatedExterior R z b)} ≠ 0)
    (hPosB : siteLaw p {ω | OpenBetween ω B (locatedExterior R z b)} ≠ 0) :
    let μ₁ := (siteLaw p)[|{ω | OpenBetween ω A (locatedExterior R z b)}]
    let μ₂ := (siteLaw p)[|{ω | OpenBetween ω B (locatedExterior R z b)}]
    ∃ γ : Measure (Config × Config), IsProbabilityMeasure γ ∧
      MeasurePreserving Prod.fst γ μ₁ ∧ MeasurePreserving Prod.snd γ μ₂ ∧
      γ.real (insideOutSuccess c W)ᶜ ≤ (1-insideOutGain qS qT K)^N := by
  let E₁ : Set Config := {ω | OpenBetween ω A (locatedExterior R z b)}
  let E₂ : Set Config := {ω | OpenBetween ω B (locatedExterior R z b)}
  let μ₁ := (siteLaw p)[|E₁]
  let μ₂ := (siteLaw p)[|E₂]
  let _ : IsProbabilityMeasure μ₁ := cond_isProbabilityMeasure hPosA
  let _ : IsProbabilityMeasure μ₂ := cond_isProbabilityMeasure hPosB
  let bad := (insideOutSuccess c W)ᶜ
  have mb : MeasurableSet bad := (measurableSet_insideOutSuccess c W).compl
  let P (k : ℕ) := InsideRecordLaw p E₁ c (J.radius (N-k))
  let Q (k : ℕ) := InsideRecordLaw p E₂ c (J.radius (N-k))
  let failure := 1-insideOutGain qS qT K
  have hGain₀ : 0 ≤ insideOutGain qS qT K := by unfold insideOutGain; positivity
  have hGain₁ : insideOutGain qS qT K ≤ 1 := by
    have hs : (qS : ℝ) ≤ 1 := by exact_mod_cast hS
    have ht : (qT : ℝ) ≤ 1 := by exact_mod_cast hT
    have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hki : (K:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
    have hprod : 0 ≤ (K:ℝ)⁻¹*(qT:ℝ) := mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hk)) (by positivity)
    unfold insideOutGain
    calc
      _ ≤ 1*1*(1*1) := mul_le_mul (mul_le_mul hs hs (by positivity) (by norm_num))
        (mul_le_mul hki ht (by positivity) (by norm_num)) hprod (by norm_num)
      _ = _ := by norm_num
  have hf₀ : 0 ≤ failure := by dsimp [failure]; linarith
  have hf₁ : failure ≤ 1 := by dsimp [failure]; linarith
  have hStep (k : ℕ) (hk : k < N) {μ ν : Measure Config}
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν) (hp : P (k+1) μ) (hq : Q (k+1) ν) :
      ∃ s : RecordStep μ ν bad (P k) (Q k), 1-failure ≤ s.matched.law.real univ := by
    let j := N-(k+1)
    have hj : j < N := by dsimp [j]; omega
    have hJ : j+1 = N-k := by dsimp [j]; omega
    have hA' : A ⊆ boxAround c (J.radius j) := fun x hx =>
      (show latticeDist c x ≤ J.radius 0 from hA hx).trans (J.mono (Nat.zero_le j))
    have hB' : B ⊆ boxAround c (J.radius j) := fun x hx =>
      (show latticeDist c x ≤ J.radius 0 from hB hx).trans (J.mono (Nat.zero_le j))
    have hF' : Disjoint (locatedExterior R z b) (boxAround c (J.radius (j+1))) :=
      hF.mono_right (fun x hx => (show latticeDist c x ≤ J.radius (j+1) from hx).trans (J.cap j hj))
    obtain ⟨s,hs⟩ := insideOut_record_step p hR (J.reference_small j hj) z c (J.search_large j hj)
      (J.history_smaller j hj) (J.trial_larger j hj) hA' hB' (J.reference_inside j hj) hF'
      hU hV hReadA hReadB hK (J.reference_pos j hj) (J.arm_ratio j hj) (J.search_rsw j hj) (J.trial_rsw j hj)
      (show InsideRecordLaw p E₁ c (J.radius j) μ from hp)
      (show InsideRecordLaw p E₂ c (J.radius j) ν from hq)
    have hbSub : bad ⊆ (trialPairSuccess c (J.radius (j+1)))ᶜ :=
      compl_subset_compl.mpr (trialPairSuccess_subset_insideOutSuccess (J.cap j hj))
    have hz : s.matched.law bad = 0 :=
      le_antisymm ((measure_mono hbSub).trans_eq s.matched.null) bot_le
    change ∃ v : RecordStep μ ν bad (InsideRecordLaw p E₁ c (J.radius (N-k)))
      (InsideRecordLaw p E₂ c (J.radius (N-k))), 1-failure ≤ v.matched.law.real univ
    rw [← hJ]
    refine ⟨⟨⟨s.matched.law,s.matched.finite,s.matched.left,s.matched.right,hz⟩,
      s.left,s.right,s.left_eq,s.right_eq⟩,?_⟩
    have H := ENNReal.toReal_mono (measure_ne_top s.matched.law univ) hs
    simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.coe_toReal,← measureReal_def] at H
    simpa only [insideOutGain,failure,sub_sub_cancel] using H
  have hN (μ ν : Measure Config) (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν)
      (hp : P N μ) (hq : Q N ν) :
      ∃ H : Subcouples μ ν bad, 1-failure^N ≤ H.law.real univ :=
    subcouple_over_records mb hf₀ hf₁ P Q hStep N le_rfl hμ hν hp hq
  obtain ⟨M₁,hM₁⟩ := initialInsideRecordMixture p (measurableSet_openBetween A (locatedExterior R z b)) c (J.radius 0)
  obtain ⟨M₂,hM₂⟩ := initialInsideRecordMixture p (measurableSet_openBetween B (locatedExterior R z b)) c (J.radius 0)
  have heP : P N = InsideRecordLaw p E₁ c (J.radius 0) := by simp [P]
  have heQ : Q N = InsideRecordLaw p E₂ c (J.radius 0) := by simp [Q]
  let init : RecordStep μ₁ μ₂ bad (InsideRecordLaw p E₁ c (J.radius 0))
    (InsideRecordLaw p E₂ c (J.radius 0)) :=
    ⟨Subcouples.zero _ _ _,M₁,M₂,by simpa [Subcouples.zero] using hM₁,by simpa [Subcouples.zero] using hM₂⟩
  obtain ⟨H,hH⟩ := init.append mb (sub_nonneg.mpr (pow_le_one₀ hf₀ hf₁)) (b := 1-failure^N)
    (fun i j hi hj => hN (init.left.law i) (init.right.law j)
      (init.left.probability i hi) (init.right.probability j hj) (heP.symm ▸ init.left.valid i hi)
      (heQ.symm ▸ init.right.valid j hj))
  have hMass : 1-failure^N ≤ H.law.real univ := by
    simpa [init,Subcouples.zero,measureReal_def] using hH
  let γ := completedCoupling μ₁ μ₂ H.law
  refine ⟨γ,completedCoupling_isProbability μ₁ μ₂ H.law H.left H.right,
    completedCoupling_fst μ₁ μ₂ H.law H.left H.right,completedCoupling_snd μ₁ μ₂ H.law H.left H.right,?_⟩
  exact (completedCoupling_real_bad_le μ₁ μ₂ H.law H.left H.right H.null).trans (by linarith only [hMass])

#print axioms insideOut_coupling_over_ladder

end KiwiLean.R404.Triangular
