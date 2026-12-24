import KiwiLean.S0005.CutReflection

/-! S0005. A half-plane survival estimate from reflection at the first
bad observation on a finite grid. No stopping-time assumptions are used. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

open scoped NNReal
variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def terminal (W : ℝ → Ω → ℂ) (B : Set ℝ) : Set Ω := {ω | (W 1 ω).re ∈ B}

private theorem first_bad (h : Brownian μ W) {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Ico (0:ℝ) 1)
    {A : Set (ℝ → ℂ)} (hm : MeasurableSet A) (hn : ∀ p ∈ A, (p t).re ≤ -a) :
    μ ((history W t ⁻¹' A) ∩ terminal W target) ≤
      μ ((history W t ⁻¹' A) ∩ terminal W (mirror a)) := by
  let M := μ.map (history W t)
  let v : ℝ≥0 := ⟨1-t,sub_nonneg.mpr ht.2.le⟩
  let N := gaussianReal 0 v
  let X (ω : Ω) := (history W t ω, ((W 1 - W t) ω).re)
  have mD : Measurable (W 1 - W t) := (h.at_meas 1).sub (h.at_meas t)
  have mX : Measurable X := (h.history_meas t).prodMk (Complex.continuous_re.measurable.comp mD)
  have E : μ.map X = M.prod N := by
    have i : IndepFun (history W t) (Complex.re ∘ (W 1 - W t)) μ :=
      (h.indep ht.1 ht.2 le_rfl).comp measurable_id (by fun_prop)
    have l := (real_law (1-t) (sub_nonneg.mpr ht.2.le)).comp_hasLaw
      (h.increment ht.1 ht.2 le_rfl)
    exact (i.map_prod_eq_prod_map_map (h.history_meas t).aemeasurable
      (Complex.continuous_re.measurable.comp mD).aemeasurable).trans (congrArg (M.prod ·) l.map_eq)
  let T (B : Set ℝ) := {x : (ℝ → ℂ) × ℝ | x.1 ∈ A ∧ (x.1 t).re + x.2 ∈ B}
  have me (B : Set ℝ) (mb : MeasurableSet B) : MeasurableSet (T B) :=
    (measurable_fst hm).inter ((show Measurable (fun x : (ℝ → ℂ) × ℝ =>
      (x.1 t).re+x.2) by fun_prop) mb)
  have e (B : Set ℝ) (mb : MeasurableSet B) :
      μ ((history W t ⁻¹' A) ∩ terminal W B) = (M.prod N) (T B) := by
    rw [←E,Measure.map_apply mX (me B mb)]
    congr 1
    ext ω
    simp [T,X,terminal,history_eval (s:=t) ⟨ht.1,le_rfl⟩]
  have F (p : ℝ → ℂ) (hp : p ∈ A) (B : Set ℝ) (mb : MeasurableSet B) :
      N (Prod.mk p ⁻¹' T B) = gaussianReal (p t).re v B := by
    have ee : Prod.mk p ⁻¹' T B = ((p t).re + ·) ⁻¹' B := by ext; simp [T,hp]
    rw [ee,←Measure.map_apply (show Measurable ((p t).re + ·) by fun_prop) mb]
    simp [N,gaussianReal_map_const_add]
  rw [e _ measurableSet_Icc,e _ (mirror_meas a),Measure.prod_apply (me _ measurableSet_Icc),
    Measure.prod_apply (me _ (mirror_meas a))]
  apply lintegral_mono
  intro p
  dsimp only
  by_cases hp : p ∈ A
  · rw [F p hp _ measurableSet_Icc,F p hp _ (mirror_meas a)]
    exact compare_hit ha (hn _ hp) (show v ≠ 0 from (show 0 < v from sub_pos.mpr ht.2).ne')
  · have ee : Prod.mk p ⁻¹' T target = ∅ := by ext; simp [T,hp]
    rw [ee,measure_empty]
    exact bot_le

def bad (W : ℝ → Ω → ℂ) (a : ℝ) (S : Set ℝ) := {ω | ∃ t ∈ S, (W t ω).re < -a}

omit [IsProbabilityMeasure μ] in
theorem bad_meas (h : Brownian μ W) (a : ℝ) {S : Set ℝ} (hs : S.Countable) :
    MeasurableSet (bad W a S) := by
  simp only [bad,←exists_prop,ofPred_exists]
  exact MeasurableSet.biUnion hs (fun t _ => measurableSet_lt (Complex.continuous_re.measurable.comp (h.at_meas t)) measurable_const)

private theorem finite_bad (h : Brownian μ W) {a : ℝ} (ha : 0 ≤ a) (S : Finset ℝ)
    (hs : (S : Set ℝ) ⊆ Ico (0:ℝ) 1) :
    μ (bad W a S ∩ terminal W target) ≤ μ (bad W a S ∩ terminal W (mirror a)) := by
  induction S using Finset.induction_on_max with
  | empty => simp [bad]
  | insert t S ht ih =>
    have hu : t ∈ Ico (0:ℝ) 1 := hs (Finset.mem_insert_self ..)
    have hS : (S : Set ℝ) ⊆ Ico (0:ℝ) 1 := fun _ hx => hs (Finset.mem_insert_of_mem hx)
    let A := {p : ℝ → ℂ | (p t).re < -a ∧ ¬∃ r ∈ S, (p r).re < -a}
    have hm : MeasurableSet A := by
      have m (r : ℝ) : MeasurableSet {p : ℝ → ℂ | (p r).re < -a} :=
        measurableSet_lt (by fun_prop) measurable_const
      apply (m t).inter
      change MeasurableSet {p : ℝ → ℂ | ∃ r ∈ S, (p r).re < -a}ᶜ
      apply MeasurableSet.compl
      simp only [←exists_prop,ofPred_exists]
      exact MeasurableSet.biUnion (Finset.countable_toSet S) (fun r _ => m r)
    have hit := first_bad h ha hu hm (fun _ hp => hp.1.le)
    have e (ω : Ω) : history W t ω ∈ A ↔ (W t ω).re < -a ∧ ω ∉ bad W a S := by
      simp only [A,mem_ofPred_eq,history_eval (s:=t) ⟨hu.1,le_rfl⟩,bad,Finset.mem_coe]
      have er (r : ℝ) (hr : r ∈ S) : history W t ω r = W r ω :=
        history_eval ⟨(hS hr).1,(ht r hr).le⟩ ω
      simp +contextual [er]
    have split (B : Set ℝ) (mb : MeasurableSet B) :
        μ (bad W a (insert t S : Finset ℝ) ∩ terminal W B) =
        μ (bad W a S ∩ terminal W B) + μ ((history W t ⁻¹' A) ∩ terminal W B) := by
      have mT : MeasurableSet (terminal W B) := (Complex.continuous_re.measurable.comp (h.at_meas 1)) mb
      rw [←measure_union _ (((h.history_meas t) hm).inter mT)]
      · congr 1
        ext ω
        simp only [mem_union,mem_inter_iff,mem_preimage,e]
        simp only [bad,mem_ofPred_eq,Finset.coe_insert,exists_mem_insert]
        by_cases k : ∃ x ∈ (S : Set ℝ), (W x ω).re < -a <;> simp only [k] <;> simp
      · exact disjoint_left.mpr fun ω hx hy => ((e ω).mp hy.1).2 hx.1
    rw [split _ measurableSet_Icc,split _ (mirror_meas a)]
    exact add_le_add (ih hS) hit

open TopologicalSpace

def grid : ℕ → Ico (0:ℝ) 1 :=
  let : Nonempty (Ico (0:ℝ) 1) := ⟨0,le_rfl,zero_lt_one⟩
  denseSeq _

theorem grid_dense : DenseRange grid := by
  let : Nonempty (Ico (0:ℝ) 1) := ⟨0,le_rfl,zero_lt_one⟩
  exact denseRange_denseSeq _

def times : Set ℝ := range (fun n => (grid n : ℝ))

theorem times_countable : times.Countable := countable_range _

def survival (W : ℝ → Ω → ℂ) (a : ℝ) : Set Ω := terminal W target \ bad W a times

omit [IsProbabilityMeasure μ] in
theorem survival_meas (h : Brownian μ W) (a : ℝ) : MeasurableSet (survival W a) :=
  ((Complex.continuous_re.measurable.comp (h.at_meas 1)) measurableSet_Icc).diff
    (bad_meas h a times_countable)

private theorem all_bad (h : Brownian μ W) {a : ℝ} (ha : 0 ≤ a) :
    μ (bad W a times ∩ terminal W target) ≤ μ (terminal W (mirror a)) := by
  let S (n : ℕ) := (Finset.range n).image (fun i => (grid i : ℝ))
  have m : Monotone S := fun _ _ hle => Finset.image_mono _ (Finset.range_mono hle)
  have he : bad W a times ∩ terminal W target =
      ⋃ n, (bad W a (S n) ∩ terminal W target) := by
    ext ω
    simp only [mem_inter_iff,mem_iUnion,bad,mem_ofPred_eq,times,S,Finset.mem_coe]
    constructor
    · rintro ⟨⟨t,⟨i,rfl⟩,ht⟩,hw⟩
      exact ⟨i+1,⟨_,Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self i)),ht⟩,hw⟩
    · rintro ⟨n,⟨t,ht,hw⟩,hω⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨⟨_,mem_range_self i,hw⟩,hω⟩
  have H : Monotone (fun n => bad W a (S n) ∩ terminal W target) := by
    rintro n j hnj ω ⟨⟨t,ht,hw⟩,hω⟩
    exact ⟨⟨_,m hnj ht,hw⟩,hω⟩
  rw [he,H.measure_iUnion]
  apply iSup_le
  intro n
  apply (finite_bad h ha (S n) ?_).trans (measure_mono inter_subset_right)
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact (grid i).2

theorem survival_mass (h : Brownian μ W) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    coeff*a ≤ μ.real (survival W a) := by
  have l := (real_law 1 zero_le_one).comp_hasLaw (h.law_eval zero_lt_one le_rfl)
  have e (B : Set ℝ) (mb : MeasurableSet B) :
      μ.real (terminal W B) = (gaussianReal 0 1).real B := by
    change (μ ((Complex.re ∘ W 1) ⁻¹' B)).toReal = _
    rw [←Measure.map_apply_of_aemeasurable l.aemeasurable mb,l.map_eq]
    rfl
  have H := normal_gap ha ha'
  rw [←e _ measurableSet_Icc,←e _ (mirror_meas a)] at H
  have I : μ.real (terminal W target ∩ bad W a times) ≤ μ.real (terminal W (mirror a)) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (by rw [inter_comm]; exact all_bad h ha)
  have M := measureReal_inter_add_sdiff (μ:=μ) (s:=terminal W target)
    (bad_meas h a times_countable)
  unfold survival
  linarith

omit mΩ in
theorem survive_barrier {a : ℝ} (ha : 0 ≤ a) {ω : Ω}
    (hw : ContinuousOn (fun t => W t ω) (Icc (0:ℝ) 1)) (h : ω ∈ survival W a) :
    ∀ t ∈ Icc (0:ℝ) 1, -a ≤ (W t ω).re := by
  intro t ht
  rcases ht.2.eq_or_lt with rfl | h'
  · exact (show -a ≤ (3:ℝ) by linarith).trans h.1.1
  have c : Continuous (fun x : Ico (0:ℝ) 1 => (W x ω).re) :=
    Complex.continuous_re.comp (continuousOn_iff_continuous_domRestrict.mp
      (hw.mono Ico_subset_Icc_self))
  exact grid_dense.induction_on (p:=fun x => -a ≤ (W x ω).re) ⟨t,ht.1,h'⟩
    (isClosed_le continuous_const c)
    (fun n => le_of_not_gt fun h' => h.2 ⟨_,mem_range_self n,h'⟩)

#print axioms survival_mass
#print axioms survive_barrier
end KiwiLean.S0005.Cut
