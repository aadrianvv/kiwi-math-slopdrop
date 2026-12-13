import KiwiLean.P5e.RestartDStop

/-! Regeneration at any a.s. finite prefix stop. Both duration and clipped
path belong to the same indivisible mark. The extended epochs retain all
failure events until the separate a.s.-finiteness step. -/
namespace KiwiLean.P5e.RestartD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

section

abbrev Stopped (d : ℕ) := ℝ≥0 × (Path d)

def clip (x : Path d) (s : ℝ≥0) : Path d where
  toFun t := x (min t s)
  continuous_toFun := x.continuous.comp (continuous_id.min continuous_const)

@[simp] theorem clip_apply (x : Path d) (s t : ℝ≥0) : clip x s t = x (min t s) := rfl

theorem clip_meas : Measurable (fun z : Path d × ℝ≥0 => clip z.1 z.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun z : Path d × ℝ≥0 => z.1 (min t z.2))
  have hc : Continuous (fun z : Path d × ℝ≥0 => z.1 (min t z.2)) :=
    continuous_fst.eval (continuous_const.min continuous_snd)
  exact hc.measurable

def stopPart (τ : Path d → ℝ≥0∞) (x : Path d) : Stopped d :=
  ((τ x).toNNReal,clip x (τ x).toNNReal)

theorem legal_part {τ : Path d → ℝ≥0∞} (h : Stop τ) : Legal τ (stopPart τ) := by
  have hm := ENNReal.measurable_toNNReal.comp h.meas
  refine ⟨hm.prodMk ((clip_meas (d := d)).comp (measurable_id.prodMk hm)),?_⟩
  intro x y hx he
  rw [stopPart,stopPart,h.equal_of_agree hx he]
  exact Prod.ext rfl (ContinuousMap.ext fun _ => he _ (min_le_right _ _))

def parts (τ : Path d → ℝ≥0∞) (i : ℕ) (x : Path d) := stopPart τ ((fresh τ)^[i] x)

theorem parts_meas {τ : Path d → ℝ≥0∞} (ht : Stop τ) (i : ℕ) : Measurable (parts τ i) :=
  (legal_part ht).1.comp ((fresh_meas ht).iterate i)

def clock (τ : Path d → ℝ≥0∞) (x : Path d) (i : ℕ) :=
  ∑ j ∈ Finset.range i, (parts τ j x).1

@[simp] theorem clock_zero (τ : Path d → ℝ≥0∞) (x : Path d) : clock τ x 0 = 0 := by
  simp [clock]

theorem clock_succ (τ : Path d → ℝ≥0∞) (x : Path d) (i : ℕ) :
    clock τ x (i+1) = clock τ x i + (parts τ i x).1 := Finset.sum_range_succ _ _

theorem iterate_fresh (τ : Path d → ℝ≥0∞) (x : Path d) (hx : x 0 = 0) (i : ℕ) :
    (fresh τ)^[i] x = shift x (clock τ x i) := by
  induction i with
  | zero =>
    apply ContinuousMap.ext
    intro t
    simp [hx]
  | succ i ih =>
    rw [Function.iterate_succ_apply',fresh,clock_succ]
    change shift ((fresh τ)^[i] x) (parts τ i x).1 = _
    rw [ih,shift_add]

theorem parts_path (τ : Path d → ℝ≥0∞) (x : Path d) (hx : x 0 = 0) (i : ℕ) (t : ℝ≥0) :
    (parts τ i x).2 t =
      x (clock τ x i + min t (parts τ i x).1) - x (clock τ x i) := by
  change (fresh τ)^[i] x (min t (parts τ i x).1) = _
  rw [iterate_fresh τ x hx,shift_apply]

end

section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)} {N : ℕ}

variable {τ : Path d → ℝ≥0∞} {A D : Set (Path d)} {E : Type*} [MeasurableSpace E]
  {g : Path d → E}

theorem restart_finite (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) (ha : MeasurableSet A)
    (hs : ∀ x ∈ A, τ x ≠ ∞ → ∀ y, Agree (τ x).toNNReal x y → y ∈ A)
    (hD : MeasurableSet D) :
    Law B (A ∩ fresh τ ⁻¹' D) = Law B A * Law B D := by
  let U := A ∩ {x | τ x ≠ ∞}
  have hu : Decided τ U := by
    refine ⟨ha.inter ((measurableSet_eq_fun ht.meas measurable_const).compl),
      fun x hx => ⟨hx.2,fun y he => ⟨hs x hx.1 hx.2 y he,?_⟩⟩⟩
    change τ y ≠ ∞
    rw [ht.equal_of_agree hx.2 he]
    exact hx.2
  have he : A =ᵐ[Law B] U := by
    filter_upwards [hf] with x hx
    exact propext ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
  have he' : (A ∩ fresh τ ⁻¹' D) =ᵐ[Law B] (U ∩ fresh τ ⁻¹' D) := by
    filter_upwards [hf] with x hx
    exact propext ⟨fun h => ⟨⟨h.1,hx⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [measure_congr he',measure_congr he,restart hB ht hu hD]

theorem fresh_preserves (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) :
    MeasurePreserving (fresh τ) (Law B) (Law B) := by
  refine ⟨fresh_meas ht,?_⟩
  ext D hD
  rw [Measure.map_apply (fresh_meas ht) hD]
  simpa only [univ_inter,measure_univ,one_mul] using
    restart_finite hB ht hf MeasurableSet.univ (fun _ _ _ _ _ => mem_univ _) hD

theorem legal_fresh (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) (hg : Legal τ g) :
    IndepFun g (fresh τ) (Law B) := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun S D hS hD => ?_
  have he : Law B (fresh τ ⁻¹' D) = Law B D := by
    rw [← Measure.map_apply (fresh_meas ht) hD,(fresh_preserves hB ht hf).map_eq]
  rw [he]
  refine restart_finite hB ht hf (hS.preimage hg.1) ?_ hD
  intro x hx hh y hy
  rw [mem_preimage,← hg.2 x y hh hy]
  exact hx

theorem parts_law (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) (i : ℕ) :
    IdentDistrib (parts τ i) (parts τ 0) (Law B) (Law B) := by
  refine ⟨(parts_meas ht _).aemeasurable,(parts_meas ht _).aemeasurable,?_⟩
  have hi := (fresh_preserves hB ht hf).iterate i
  change (Law B).map (stopPart τ ∘ (fresh τ)^[i]) = (Law B).map (stopPart τ)
  rw [← Measure.map_map (legal_part ht).1 hi.measurable,hi.map_eq]

end

section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)} {N : ℕ}

variable {τ : Path d → ℝ≥0∞}

theorem parts_box (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) (n : ℕ) (D : ℕ → Set (Stopped d))
    (hd : ∀ i, MeasurableSet (D i)) :
    Law B (⋂ i ∈ Finset.range n, parts τ i ⁻¹' D i) =
      ∏ i ∈ Finset.range n, Law B (parts τ 0 ⁻¹' D i) := by
  induction n generalizing D with
  | zero => simp
  | succ n ih =>
    let U := ⋂ i ∈ Finset.range n, parts τ i ⁻¹' D (i+1)
    have hu : MeasurableSet U := MeasurableSet.iInter fun i => MeasurableSet.iInter
      fun _ => (hd (i+1)).preimage (parts_meas ht i)
    have he : (⋂ i ∈ Finset.range (n+1), parts τ i ⁻¹' D i) =
        (stopPart τ ⁻¹' D 0) ∩ (fresh τ ⁻¹' U) := by
      ext x
      simp only [U,mem_iInter,mem_preimage,mem_inter_iff,Finset.mem_range]
      constructor
      · intro hh
        exact ⟨hh 0 (by omega),fun i hi => hh (i+1) (by omega)⟩
      · rintro ⟨h₀,h₁⟩ (_|i) hi
        · exact h₀
        · exact h₁ i (by omega)
    rw [he,Finset.prod_range_succ',mul_comm]
    have hh := indepFun_iff_measure_inter_preimage_eq_mul.mp
      (legal_fresh hB ht hf (legal_part ht)) (D 0) U (hd 0) hu
    rw [← Measure.map_apply (fresh_meas ht) hu,(fresh_preserves hB ht hf).map_eq] at hh
    exact hh.trans (congrArg (fun z => Law B (stopPart τ ⁻¹' D 0)*z)
      (ih (fun i => D (i+1)) (fun i => hd (i+1))))

/-- Independence of the whole stopped pieces, including their duration.
No independence between the path and the duration of a piece is asserted. -/
theorem parts_iid (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) : iIndepFun (parts τ) (Law B) := by
  classical
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_
  intro S D hD
  obtain ⟨n,hs⟩ := S.exists_nat_subset_range
  let T (i : ℕ) : Set (Stopped d) := if i ∈ S then D i else univ
  have hm (i : ℕ) : MeasurableSet (T i) := by
    unfold T
    split
    · exact hD i (by assumption)
    · exact MeasurableSet.univ
  have he : (⋂ i ∈ S, parts τ i ⁻¹' D i) = ⋂ i ∈ Finset.range n, parts τ i ⁻¹' T i := by
    ext x
    simp only [mem_iInter,mem_preimage]
    constructor
    · intro h i _
      by_cases hi : i ∈ S
      · simpa only [T,ite_eq_left hi] using h i hi
      · simp [T,hi]
    · intro h i hi
      simpa only [T,ite_eq_left hi] using h i (hs hi)
  rw [he,parts_box hB ht hf n T hm]
  refine (Finset.prod_subset hs (f := fun i => Law B (parts τ 0 ⁻¹' T i))
    (fun i _ hi => by simp [T,hi])).symm.trans ?_
  refine Finset.prod_congr rfl fun i hi => ?_
  have hTi : T i = D i := by simp [T,hi]
  rw [hTi,← Measure.map_apply (parts_meas ht 0) (hD i hi),
    ← Measure.map_apply (parts_meas ht i) (hD i hi),(parts_law hB ht hf i).map_eq]

end

section

variable {τ σ : Path d → ℝ≥0∞} {A D : Set (Path d)}

theorem Stop.of_agree (hm : Measurable τ)
    (he : ∀ x y, τ x ≠ ∞ → Agree (τ x).toNNReal x y → τ y = τ x) : Stop τ := by
  refine ⟨hm,fun s => ⟨measurableSet_le hm measurable_const,?_⟩⟩
  have hh (x y : Path d) (ha : Agree s x y) (hx : τ x ≤ (s:ℝ≥0∞)) : τ y ≤ (s:ℝ≥0∞) := by
    have hf := ne_top_of_le_ne_top ENNReal.coe_ne_top hx
    have hl := ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hf).le.trans hx)
    exact (he x y hf (fun t ht => ha t (ht.trans hl))).le.trans hx
  exact fun x y ha => ⟨hh x y ha,hh y x (fun t ht => (ha t ht).symm)⟩

def after (τ σ : Path d → ℝ≥0∞) (x : Path d) := τ x + σ (fresh τ x)

theorem after_finite {x : Path d} :
    after τ σ x ≠ ∞ ↔ τ x ≠ ∞ ∧ σ (fresh τ x) ≠ ∞ := ENNReal.add_ne_top

theorem agree_after (ht : Stop τ) {x y : Path d} (hf : after τ σ x ≠ ∞)
    (he : Agree (after τ σ x).toNNReal x y) :
    Agree (τ x).toNNReal x y ∧
    Agree (σ (fresh τ x)).toNNReal (fresh τ x) (fresh τ y) := by
  obtain ⟨h₁,h₂⟩ := after_finite.mp hf
  rw [after,ENNReal.toNNReal_add h₁ h₂] at he
  have ha : Agree (τ x).toNNReal x y :=
    fun t hh => he t (hh.trans le_self_add)
  refine ⟨ha,fun t hh => ?_⟩
  have hu : (τ x).toNNReal + t ≤ (τ x).toNNReal + (σ (fresh τ x)).toNNReal :=
    add_le_add le_rfl hh
  rw [fresh,fresh,ht.equal_of_agree h₁ ha,shift_apply,shift_apply,he _ hu,ha _ le_rfl]

theorem Stop.after (ht : Stop τ) (hs : Stop σ) : Stop (RestartD.after τ σ) := by
  refine Stop.of_agree (τ := RestartD.after τ σ) (ht.meas.add (hs.meas.comp (fresh_meas ht))) ?_
  intro x y hf he
  obtain ⟨h₁,h₂⟩ := after_finite.mp hf
  obtain ⟨ha,hb⟩ := agree_after ht hf he
  rw [RestartD.after,RestartD.after,ht.equal_of_agree h₁ ha,hs.equal_of_agree h₂ hb]

theorem Decided.after (ha : Decided τ A) (ht : Stop τ) (hd : Decided σ D) :
    Decided (RestartD.after τ σ) (A ∩ fresh τ ⁻¹' D) := by
  refine ⟨ha.1.inter (hd.1.preimage (fresh_meas ht)),fun x hx => ?_⟩
  obtain ⟨h₁,hA⟩ := ha.2 x hx.1
  obtain ⟨h₂,hD⟩ := hd.2 (fresh τ x) hx.2
  have hf : RestartD.after τ σ x ≠ ∞ := after_finite.mpr ⟨h₁,h₂⟩
  refine ⟨hf,fun y he => ?_⟩
  obtain ⟨hu,hv⟩ := agree_after ht hf he
  exact ⟨hA y hu,hD _ hv⟩

theorem fresh_after {x : Path d} (hf : after τ σ x ≠ ∞) :
    fresh (after τ σ) x = fresh σ (fresh τ x) := by
  obtain ⟨h₁,h₂⟩ := after_finite.mp hf
  change shift x (after τ σ x).toNNReal =
    shift (shift x (τ x).toNNReal) (σ (fresh τ x)).toNNReal
  rw [after,ENNReal.toNNReal_add h₁ h₂,shift_add]

def delay (τ : Path d → ℝ≥0∞) (R : ℝ≥0) (x : Path d) := τ x + (R:ℝ≥0∞)

theorem Stop.delay (ht : Stop τ) (R : ℝ≥0) : Stop (RestartD.delay τ R) :=
  ht.after (const_stop R)

theorem normWindow_known {T : Set (Piece d)} (hT : MeasurableSet T) (R : ℝ≥0) :
    Known R (normWindow R ⁻¹' T) := by
  refine ⟨hT.preimage (normWindow_meas (d := d) _),fun x y he => ?_⟩
  have hh : normWindow R x = normWindow R y := by
    apply ContinuousMap.ext
    intro u
    have hl : time u ≤ 1 := u.property.2
    rw [normWindow_apply,normWindow_apply,he _ (mul_le_of_le_one_right (show 0 ≤ R from bot_le) hl)]
  rw [mem_preimage,mem_preimage,hh]

theorem Decided.delay_window (ha : Decided τ A) (ht : Stop τ)
    {T : Set (Piece d)} (hT : MeasurableSet T) (R : ℝ≥0) :
    Decided (delay τ R) (A ∩ (normWindow R ∘ fresh τ) ⁻¹' T) :=
  ha.after ht (normWindow_known hT R).decided

end

section

variable {τ : Path d → ℝ≥0∞} {x : Path d} {n : ℕ}

/-- The sum of the first n stopping durations, retaining infinity
instead of converting a failed trial into a zero-length segment. -/
def epoch (τ : Path d → ℝ≥0∞) : ℕ → Path d → ℝ≥0∞
  | 0 => fun _ => 0
  | n+1 => after τ (epoch τ n)

theorem Stop.epoch (ht : Stop τ) (n : ℕ) : Stop (RestartD.epoch τ n) := by
  induction n with
  | zero => exact const_stop (0:ℝ≥0)
  | succ n ih => exact ht.after ih

theorem epoch_toNNReal (hf : epoch τ n x ≠ ∞) :
    (epoch τ n x).toNNReal = clock τ x n := by
  induction n generalizing x with
  | zero => simp [epoch]
  | succ n ih =>
    rw [epoch] at hf ⊢
    obtain ⟨h₁,h₂⟩ := after_finite.mp hf
    rw [after,ENNReal.toNNReal_add h₁ h₂,ih h₂,add_comm (τ x).toNNReal]
    exact (Finset.sum_range_succ' (fun i => (parts τ i x).1) n).symm

theorem epoch_eq_clock (hf : epoch τ n x ≠ ∞) :
    epoch τ n x = (clock τ x n : ℝ≥0∞) := by
  rw [← epoch_toNNReal hf,ENNReal.coe_toNNReal hf]

theorem fresh_epoch (hx : x 0 = 0) (hf : epoch τ n x ≠ ∞) :
    fresh (epoch τ n) x = (fresh τ)^[n] x := by
  rw [fresh,epoch_toNNReal hf,iterate_fresh τ x hx]

theorem Stop.decided_finite (ht : Stop τ) : Decided τ {x | τ x ≠ ∞} := by
  refine ⟨(measurableSet_eq_fun ht.meas measurable_const).compl,
    fun x hx => ⟨hx,fun y he => ?_⟩⟩
  change τ y ≠ ∞
  rw [ht.equal_of_agree hx he]
  exact hx

/-- A success depending on the duration and clipped path is known
at the corresponding extended epoch, before drawing the exit path. -/
theorem epoch_decided (ht : Stop τ) (n : ℕ) {S : Set (Stopped d)} (hs : MeasurableSet S)
    {A : Set (Path d)} (ha : ∀ x, epoch τ n x ≠ ∞ →
      (x ∈ A ↔ stopPart (epoch τ n) x ∈ S)) :
    Decided (epoch τ n) ({x | epoch τ n x ≠ ∞} ∩ A) := by
  have he : {x | epoch τ n x ≠ ∞} ∩ A =
      {x | epoch τ n x ≠ ∞} ∩ stopPart (epoch τ n) ⁻¹' S := by
    ext x
    exact and_congr_right (ha x)
  rw [he]
  exact (ht.epoch n).decided_finite.test (legal_part (ht.epoch n)) hs

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)}

theorem epoch_finite (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) (n : ℕ) :
    ∀ᵐ x ∂Law B, epoch τ n x ≠ ∞ := by
  induction n with
  | zero => simp [epoch]
  | succ n ih =>
    have hh := (fresh_preserves hB ht hf).quasiMeasurePreserving.ae ih
    filter_upwards [hf,hh] with x hx h'
    change after τ (epoch τ n) x ≠ ∞
    exact after_finite.mpr ⟨hx,h'⟩

theorem epoch_measure (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) (n : ℕ) (A : Set (Path d)) :
    Law B ({x | epoch τ n x ≠ ∞} ∩ A) = Law B A := by
  apply measure_congr
  filter_upwards [epoch_finite hB ht hf n] with x hx
  exact propext ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩

end

#print axioms parts_law
#print axioms parts_iid
#print axioms epoch_decided
#print axioms epoch_finite

end
end KiwiLean.P5e.RestartD
