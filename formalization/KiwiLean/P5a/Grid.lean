module

public import KiwiLean.P5a.Nested
public import KiwiLean.P5a.StoppedCounts

/-! Use the same independent array for the nested sign queries and
the reserved-tree recursion. Ranks in the array start at 1. -/
@[expose] public section
namespace KiwiLean.P5a.Query
open ProbabilityTheory MeasureTheory Finset Real

variable {Ω : Type*} {M : MeasurableSpace Ω} {μ : Measure Ω} {Z : Grid → Ω → ℕ}
    {m k a h : ℕ} {δ u : ℝ}

def gridRows (m : ℕ) (Z : Grid → Ω → ℕ) (j : ℕ) (ω : Ω) (i : Fin (2*m)) :=
  Z (j,i.val+1) ω

def earlierRows (j : ℕ) := {p : Grid | p.1 < j}

def past (Z : Grid → Ω → ℕ) (j : ℕ) (ω : Ω) (p : earlierRows j) := Z p.val ω

def gridPast (hm : ∀ j, Measurable (Z j)) : Filtration ℕ M where
  seq j := MeasurableSpace.comap (past Z j) inferInstance
  mono' := by
    intro i j hij
    refine measurable_iff_comap_le.mp ?_
    let : MeasurableSpace Ω := MeasurableSpace.comap (past Z j) inferInstance
    refine Measurable.of_eval ?_
    intro p
    let q : earlierRows j := ⟨p.val, lt_of_lt_of_le p.property hij⟩
    exact (measurable_pi_apply q).comp (comap_measurable (past Z j))
  le' i := (show Measurable (past Z i) from Measurable.of_eval fun p => hm p.val).comap_le

theorem freshRows (m : ℕ) (hz : iIndepFun Z μ) (hm : ∀ j, Measurable (Z j))
    (hl : ∀ j l, μ.real {ω | Z j ω = l} = generationMass a l) :
    FreshForestRows μ (gridPast hm) a m (gridRows m Z) := by
  have : IsProbabilityMeasure μ := hz.isProbabilityMeasure
  constructor
  · intro j
    let : MeasurableSpace Ω := gridPast hm (j+1)
    refine Measurable.of_eval ?_
    intro i
    let q : earlierRows (j+1) := ⟨(j,i.val+1),Nat.lt_succ_self _⟩
    exact (measurable_pi_apply q).comp (comap_measurable (past Z (j+1)))
  · intro j
    let T := {p : Grid | p.1 = j}
    have hd : Disjoint (earlierRows j) T :=
      Set.disjoint_left.mpr fun p hp ht => (show p.1 < j from hp).ne ht
    let g (x : T → ℕ) (i : Fin (2*m)) := x ⟨(j,i.val+1),rfl⟩
    have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
    exact (hz.indepFun_set _ _ hd hm).comp measurable_id hg
  · intro j x
    let f (i : Fin (2*m)) : Grid := (j,i.val+1)
    have hf : Function.Injective f := fun _ _ he =>
      Fin.ext (Nat.succ.inj (congrArg Prod.snd he))
    have hR : Measurable (gridRows m Z j) := Measurable.of_eval fun i => hm (f i)
    rw [measureReal_def,Measure.map_apply hR (measurableSet_singleton _)]
    exact generation_band_law _ (hz.precomp hf) (fun i => hm _) (fun i => hl _) x

open Classical in
noncomputable def histories (h : ℕ) : Finset Signs :=
  (((range (scanLength h)).image fun i => (scanLevel i,scanCell i)).powerset).image signs

theorem histories_card (h : ℕ) : (histories h).card ≤ 2^scanLength h := by
  classical
  unfold histories
  refine card_image_le.trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (card_image_le.trans_eq (card_range _))

theorem Window.possible (w : Window k m h δ) (x : Grid → ℕ) :
    signs (w.schedule.plan.run (scanLength h) x) ∈ histories h := by
  classical
  suffices ∀ j : ℕ, w.schedule.plan.run j x ⊆ (range j).image (fun i => (scanLevel i,scanCell i)) from
    mem_image.mpr ⟨_,mem_powerset.mpr (this _),rfl⟩
  intro j
  induction j with
  | zero => exact empty_subset _
  | succ j ih =>
    rw [QueryPlan.run,range_add_one,image_insert]
    change (if 0 < _ then insert (scanLevel j,scanCell j) _ else _ : History) ⊆ _
    split
    · exact Finset.insert_subset_insert _ ih
    · exact ih.trans (subset_insert _ _)

/-- The event used to charge failures may include profiles that were
not chosen. This avoids conditioning the row recursion on its own signs. -/
def success (Z : Grid → Ω → ℕ) (k m h : ℕ) (δ u : ℝ) : Set Ω :=
  {ω | ∀ σ : histories h, ∀ i < k,
    |stoppedError (gridRows m Z) (sampledSurvival σ.val δ h k) u i ω| ≤ u}

theorem measurable_success (k h : ℕ) (δ u : ℝ)
    (hf : FreshForestRows μ (gridPast hm) a m (gridRows m Z)) :
    MeasurableSet (success Z k m h δ u) := by
  unfold success
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun σ => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  let r := sampledSurvival σ.val δ h k
  have hc := (measurable_stoppedCount hf r u i).mono ((gridPast hm).le i) le_rfl
  exact measurableSet_le ((measurable_of_countable
    (fun z : ℕ => |(z:ℝ) - m * r i|)).comp hc) measurable_const

theorem Window.failure (w : Window k m h δ)
    (hz : iIndepFun Z μ) (hm : ∀ j, Measurable (Z j))
    (hl : ∀ j l, μ.real {ω | Z j ω = l} = generationMass a l)
    (ha : 1 ≤ a) (hu : 2 * (k : ℝ) ≤ u) (hum : u ≤ m) :
    μ.real (success Z k m h δ u)ᶜ ≤
      k * ((2:ℝ)^scanLength h * (2 * exp (-min ((u/2)^2 / (m*a*k)) (u/2/a) / 128))) := by
  have : IsProbabilityMeasure μ := hz.isProbabilityMeasure
  have hb := stopped_tent_failure (freshRows m hz hm hl) ha (w.pos.trans_le w.roots)
    w.amplitude.le w.slope w.pos hu hum (histories h)
  have hc : ((histories h).card:ℝ) ≤ (2:ℝ)^scanLength h := by exact_mod_cast histories_card h
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) (hb.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)))
  intro ω hω
  by_contra! hbad
  apply hω
  intro σ i hi
  exact le_of_not_gt fun he => hbad ⟨σ.val,σ.property,i,hi,he⟩

theorem Window.chosen_error (w : Window k m h δ) {ω : Ω}
    (hg : ω ∈ success Z k m h δ u) {i : ℕ} (hi : i < k) :
    let σ := signs (w.schedule.plan.run (scanLength h) (array Z ω))
    |stoppedError (gridRows m Z) (sampledSurvival σ δ h k) u i ω| ≤ u :=
  hg ⟨_, w.possible _⟩ i hi

/-- Joint conclusion for the adaptive queries and the rounded recursion on
one array of iid generation counts. The error test can depend on all rows. -/
theorem Window.successful_gain (w : Window k m h δ)
    (hz : iIndepFun Z μ) (hm : ∀ j, Measurable (Z j))
    (hl : ∀ j l, μ.real {ω | Z j ω = l} = generationMass a l)
    (ha : 1 ≤ a) (hka : k*a ≤ m) (hu : 2*(k:ℝ) ≤ u) (hum : u ≤ m)
    (hsmall : (k:ℝ) * ((2:ℝ)^scanLength h *
      (2 * exp (-min ((u/2)^2 / (m*a*k)) (u/2/a) / 128))) ≤ 1/2048) :
    (h:ℝ) * √((k:ℝ)*a*m*δ) / 192 ≤
      ∫ ω, ∑ i ∈ range (scanLength h),
        (success Z k m h δ u).indicator (w.schedule.plan.reward Z i) ω ∂μ := by
  have : IsProbabilityMeasure μ := hz.isProbabilityMeasure
  exact w.nested_gain hz hm hl ha hka (measurable_success _ _ _ _ (freshRows m hz hm hl))
    ((w.failure hz hm hl ha hu hum).trans hsmall)

end KiwiLean.P5a.Query
