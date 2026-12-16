import KiwiLean.R398.ExteriorLaw

/-! An actual adaptive trial on two annuli. Search each configuration
independently for an enclosing circuit, then put the common label
mass from the inner trial on configurations with a shared interior.
Everything put aside on failure is still a mixture of true finite
exterior-record conditioned laws. -/

namespace KiwiLean.R398.Arm

open Set Real MeasureTheory ProbabilityTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

def sharedFailure (A U V : Set Site) : Set (Config×Config) :=
  (⋃ C : LatticeCycle, if A ⊆ C.inside 0 then fixedCircuitSuccess C U V else ∅)ᶜ

private theorem latticeCycle_countable : Countable LatticeCycle := by
  let f : LatticeCycle → ((k : ℕ) × (Fin (k+2) → Site)) := fun C => ⟨C.order,C.vertex⟩
  apply Function.Injective.countable (f := f)
  intro C D h
  obtain ⟨n,u,_,_,_⟩ := C
  obtain ⟨m,v,_,_,_⟩ := D
  have hn := (Sigma.ext_iff.mp h).1
  change n = m at hn
  subst m
  have hv := (Sigma.ext_iff.mp h).2
  change HEq u v at hv
  obtain rfl := eq_of_heq hv
  rfl

theorem measurable_sharedFailure {A U V : Set Site} (fU : U.Finite) (fV : V.Finite) :
    MeasurableSet (sharedFailure A U V) := by
  let := latticeCycle_countable
  unfold sharedFailure
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro C
  split_ifs
  · exact measurableSet_fixedCircuitSuccess C fU fV
  · exact MeasurableSet.empty

theorem sharedCircuit_of_notMem_sharedFailure {A U V : Set Site} {z : Config×Config}
    (h : z ∉ sharedFailure A U V) : SharedCircuit A U V z.1 z.2 := by
  obtain ⟨C,hC⟩ := mem_iUnion.mp (notMem_compl_iff.mp h)
  by_cases hh : A ⊆ C.inside 0
  · exact sharedCircuit_of_fixedCircuitSuccess hh (by simpa only [hh,ite_true] using hC)
  · simp only [hh,ite_false,mem_empty_iff_false] at hC

private theorem sharedFailure_subset_trialBad {A U V : Set Site} {n : ℕ}
    (hn : 20 ≤ n) (sub : A ⊆ boxAround 0 (n/4)) : sharedFailure A U V ⊆ trialBad n U V := by
  apply compl_subset_compl.mpr
  intro z hz
  obtain ⟨C,hC⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨C.val,?_⟩
  simpa only [sub.trans (C.inner_box_inside hn),ite_true] using hC

theorem pairwise_trialLabel (n : ℕ) :
    Pairwise (Function.onFun Disjoint (trialLabel (n := n))) := by
  intro C D ne
  exact Set.disjoint_left.mpr (fun ω (hC : ω ∈ trialLabel C) (hD : ω ∈ trialLabel D) =>
    ne (Option.some.inj (hC.symm.trans hD)))

theorem measurable_trialLabel {n : ℕ} (C : AnnularCandidate (0:Site) n) :
    MeasurableSet (trialLabel C) :=
  (trialLabel_band_local C).measurableSet (trialBand_finite n)

private theorem innerBox_mono {n r : ℕ} (h : n ≤ r) : boxAround 0 n ⊆ boxAround 0 r :=
  fun _ hx => mem_boxAround_zero.mpr ((mem_boxAround_zero.mp hx).trans h)

/-- The only new probabilistic input is ordinary open-circuit RSW
in the fixed square annulus between radii `n/2` and `n`. -/
structure AnnularSearchRSW (c : ℝ) : Prop where
  pos : 0 < c
  lower : ∀ n : ℕ, 20 ≤ n → c ≤ (siteLaw critical).real (trialSuccess n)

theorem AttachmentRSW.le_one {p : ℝ} (rs : AttachmentRSW p) : p ≤ 1 :=
  (rs.across 1 le_rfl).trans measureReal_le_one

theorem AnnularSearchRSW.le_one {c : ℝ} (rs : AnnularSearchRSW c) : c ≤ 1 :=
  (rs.lower 20 le_rfl).trans measureReal_le_one

set_option maxHeartbeats 1500000 in
theorem fresh_circuit_step {p c L : ℝ} (rs : AttachmentRSW p) (search : AnnularSearchRSW c)
    {n : ℕ} (hn : 20 ≤ n)
    (env : AnnularCandidate.ExteriorEnvelope (0:Site) n)
    (env' : AnnularCandidate.ExteriorEnvelope (0:Site) (256*n))
    (lp : 0 ≤ L) (subL : disk L ⊆ boxAround 0 (n/4))
    {A U V : Set Site} (subA : A ⊆ boxAround 0 (n/4))
    (fU : U.Finite) (fV : V.Finite)
    (subU : boxAround 0 (256*n) ⊆ U) (subV : boxAround 0 (256*n) ⊆ V)
    {μ ν : Measure Config} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (exU : ExteriorLaw U L (256*n) μ) (exV : ExteriorLaw V L (256*n) ν) :
    ∃ s : RecordStep μ ν (sharedFailure A U V) (ExteriorLaw U L (n/4)) (ExteriorLaw V L (n/4)),
      p^2*c^3 ≤ s.matched.law.real univ := by
  let B := boxAround (0:Site) (n/4)
  let YU := exteriorCoordinates U (256*n)
  let YV := exteriorCoordinates V (256*n)
  let ZU := exteriorCoordinates U (n/4)
  let ZV := exteriorCoordinates V (n/4)
  let AU := recordAtom ZU
  let AV := recordAtom ZV
  let bad := sharedFailure A U V
  have mbad : MeasurableSet bad := measurable_sharedFailure fU fV
  have hμ : ∃ g : YU → Bool, siteLaw critical (reach U L ∩ recordAtom YU g) ≠ 0 ∧
      μ = (reachLaw U L)[|recordAtom YU g] := exU
  have hν : ∃ g : YV → Bool, siteLaw critical (reach V L ∩ recordAtom YV g) ≠ 0 ∧
      ν = (reachLaw V L)[|recordAtom YV g] := exV
  obtain ⟨gU,pgU,hgU⟩ := hμ
  obtain ⟨gV,pgV,hgV⟩ := hν
  let EU := recordAtom YU gU
  let EV := recordAtom YV gV
  have mEU : MeasurableSet EU := (recordAtom_local YU gU).measurableSet (finite_exteriorCoordinates fU _)
  have mEV : MeasurableSet EV := (recordAtom_local YV gV).measurableSet (finite_exteriorCoordinates fV _)
  have mAU (g : ZU → Bool) : MeasurableSet (AU g) :=
    (recordAtom_local ZU g).measurableSet (finite_exteriorCoordinates fU _)
  have mAV (g : ZV → Bool) : MeasurableSet (AV g) :=
    (recordAtom_local ZV g).measurableSet (finite_exteriorCoordinates fV _)
  let : IsFiniteMeasure (reachLaw U L) := by unfold reachLaw; infer_instance
  let : IsFiniteMeasure (reachLaw V L) := by unfold reachLaw; infer_instance
  have qU : c ≤ μ.real (trialSuccess (256*n)) := (search.lower (256*n) (by omega)).trans (by
    rw [hgU]
    have hdis : Disjoint YU (trialBand (256*n)) :=
      Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy.2)
    exact search_trialSuccess (A := YU) (g := gU) (n := 256*n)
      (finite_exteriorCoordinates fU (256*n)) fU hdis pgU)
  have qV : c ≤ ν.real (trialSuccess (256*n)) := (search.lower (256*n) (by omega)).trans (by
    rw [hgV]
    have hdis : Disjoint YV (trialBand (256*n)) :=
      Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy.2)
    exact search_trialSuccess (A := YV) (g := gV) (n := 256*n)
      (finite_exteriorCoordinates fV (256*n)) fV hdis pgV)
  have nSmall : n/4 < n/2 := by omega
  have bigSmall : n/4 < (256*n)/2 := by omega
  have inBig : boxAround 0 n ⊆ boxAround 0 (256*n) := innerBox_mono (by omega)
  have bandU : trialBand n ⊆ ZU := fun x hx =>
    ⟨subU (inBig hx.2),trialBand_avoids_box nSmall hx⟩
  have bandV : trialBand n ⊆ ZV := fun x hx =>
    ⟨subV (inBig hx.2),trialBand_avoids_box nSmall hx⟩
  have bandU' : trialBand (256*n) ⊆ ZU := fun x hx => ⟨subU hx.2,trialBand_avoids_box bigSmall hx⟩
  have bandV' : trialBand (256*n) ⊆ ZV := fun x hx => ⟨subV hx.2,trialBand_avoids_box bigSmall hx⟩
  have htrial (Γ Θ : AnnularCandidate (0:Site) (256*n))
      (g : μ (trialLabel Γ) ≠ 0) (h : ν (trialLabel Θ) ≠ 0) :
      ∃ H : Subcouples (μ[|trialLabel Γ]) (ν[|trialLabel Θ]) bad,
        ENNReal.ofReal (p^2*c) ≤ H.law univ ∧
          Atomwise μ AU (H.law.map Prod.fst) ∧ Atomwise ν AV (H.law.map Prod.snd) := by
    let EU' := EU ∩ trialLabel Γ
    let EV' := EV ∩ trialLabel Θ
    have eU : μ[|trialLabel Γ] = (reachLaw U L)[|EU'] := by
      rw [hgU,cond_cond_eq_cond_inter mEU (measurable_trialLabel Γ)]
    have eV : ν[|trialLabel Θ] = (reachLaw V L)[|EV'] := by
      rw [hgV,cond_cond_eq_cond_inter mEV (measurable_trialLabel Θ)]
    have posU : siteLaw critical (reach U L ∩ EU') ≠ 0 := by
      rw [hgU,reachLaw,cond_cond_eq_cond_inter (reach_measurable fU L) mEU,
        cond_apply ((reach_measurable fU L).inter mEU),inter_assoc] at g
      exact (mul_ne_zero_iff.mp g).2
    have posV : siteLaw critical (reach V L ∩ EV') ≠ 0 := by
      rw [hgV,reachLaw,cond_cond_eq_cond_inter (reach_measurable fV L) mEV,
        cond_apply ((reach_measurable fV L).inter mEV),inter_assoc] at h
      exact (mul_ne_zero_iff.mp h).2
    have lEU : SiteLocal Γ.insideᶜ EU' := by
      change SiteLocal Γ.insideᶜ (recordAtom YU gU ∩ {ω | AnnularCandidate.select 0 (256*n) ω = some Γ})
      have s : YU ⊆ Γ.insideᶜ := fun x hx hx' => hx.2 (Γ.inside_subset_box hx')
      simpa only [union_self] using ((recordAtom_local YU gU).mono s).inter (selectedCircuit_local env' Γ)
    have lEV : SiteLocal Θ.insideᶜ EV' := by
      change SiteLocal Θ.insideᶜ (recordAtom YV gV ∩ {ω | AnnularCandidate.select 0 (256*n) ω = some Θ})
      have s : YV ⊆ Θ.insideᶜ := fun x hx hx' => hx.2 (Θ.inside_subset_box hx')
      simpa only [union_self] using ((recordAtom_local YV gV).mono s).inter (selectedCircuit_local env' Θ)
    obtain ⟨J,fJ,lJ,rJ,bJ,mJ,eqL,eqR⟩ := trialRecord_match rs lp hn env subL fU fV Γ Θ
      (Γ.inside_subset_box.trans subU) (Θ.inside_subset_box.trans subV)
      lEU lEV (mEU.inter (measurable_trialLabel Γ)) (mEV.inter (measurable_trialLabel Θ))
      (fun ω hw => (AnnularCandidate.select_some_spec hw.2).1)
      (fun ω hw => (AnnularCandidate.select_some_spec hw.2).1) posU posV
    have bJ' : J bad = 0 := le_antisymm ((measure_mono
      (sharedFailure_subset_trialBad (U := U) (V := V) hn subA)).trans_eq bJ) bot_le
    refine ⟨⟨J,fJ,eU ▸ lJ,eV ▸ rJ,bJ'⟩,mJ ▸ trialWeight_mass lp (search.lower n hn),?_,?_⟩
    · change Atomwise μ AU (J.map Prod.fst)
      rw [eqL]
      apply Atomwise.sum mAU
      intro C
      rw [← eU,cond_cond_eq_cond_inter (measurable_trialLabel Γ) (measurable_trialLabel C)]
      exact (Atomwise.cond mAU ((recordAtom_constant (trialLabel_band_local Γ) bandU').inter
        (recordAtom_constant (trialLabel_band_local C) bandU))).smul _
    · change Atomwise ν AV (J.map Prod.snd)
      rw [eqR]
      apply Atomwise.sum mAV
      intro C
      rw [← eV,cond_cond_eq_cond_inter (measurable_trialLabel Θ) (measurable_trialLabel C)]
      exact (Atomwise.cond mAV ((recordAtom_constant (trialLabel_band_local Θ) bandV').inter
        (recordAtom_constant (trialLabel_band_local C) bandV))).smul _
  obtain ⟨J,hJ,hLeft,hRight⟩ := sum_pair_subcouples μ ν (trialLabel (n := 256*n))
    (trialLabel (n := 256*n)) measurable_trialLabel measurable_trialLabel
    (pairwise_trialLabel _) (pairwise_trialLabel _) mAU mAV mbad _ htrial
  obtain ⟨M,hM⟩ := exterior_next_mixture fU (by omega : n/4 ≤ 256*n) exU J.left hLeft
  obtain ⟨N,hN⟩ := exterior_next_mixture fV (by omega : n/4 ≤ 256*n) exV J.right hRight
  refine ⟨⟨J,M,N,hM,hN⟩,?_⟩
  rw [← trialSuccess_eq_union] at hJ
  have cpos := search.pos
  have hh := ENNReal.toReal_mono (measure_ne_top J.law univ) hJ
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh
  change μ.real (trialSuccess (256*n)) * ν.real (trialSuccess (256*n)) * (p^2*c) ≤ J.law.real univ at hh
  calc
    _ = c*c*(p^2*c) := by ring
    _ ≤ μ.real (trialSuccess (256*n)) * ν.real (trialSuccess (256*n)) * (p^2*c) := by
      gcongr
    _ ≤ _ := hh

end
end KiwiLean.R398.Arm
