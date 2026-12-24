import KiwiLean.P5e.RestartDPath
import KiwiLean.P5e.RestartComposition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Monotone

/-! Restart of the full recentered path on any decided success event.
The stop need not be finite outside the event. Closed-target hits are allowed. -/
namespace KiwiLean.P5e.RestartD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)} {N : ℕ}

def fill (k : ℕ) (u : ↥(Iio k) → Piece d) : Tape d :=
  fun i => if hi : i < k then u ⟨i,hi⟩ else 0

def tail (k : ℕ) (v : ↥(Ici k) → Piece d) : Tape d :=
  fun i => v ⟨k+i,Nat.le_add_right k i⟩

theorem fill_meas (k : ℕ) : Measurable (fill (d := d) k) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i < k
  · simp only [fill,dite_eq_left h]
    exact measurable_pi_apply _
  · simp [fill,h]

theorem tail_meas (k : ℕ) : Measurable (tail (d := d) k) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem shift_integer (B : ProbabilityMeasure (Piece d)) (k : ℕ) {A D : Set (Path d)}
    (hA : Known k A) (hD : MeasurableSet D) :
    Law B (A ∩ (fun x => shift x k) ⁻¹' D) = Law B A * Law B D := by
  let S := Iio k
  let T := Ici k
  let U (w : Tape d) (i : ↥S) := w i
  let V (w : Tape d) (i : ↥T) := w i
  let P := (stitch ∘ fill k) ⁻¹' A
  let Q' := (stitch ∘ tail k) ⁻¹' D
  have hp : MeasurableSet P := hA.1.preimage ((stitch_meas (d := d)).comp (fill_meas (d := d) k))
  have hq : MeasurableSet Q' := hD.preimage ((stitch_meas (d := d)).comp (tail_meas (d := d) k))
  have hx : iIndepFun (fun i (w : Tape d) => w i) (tapes B) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (B : Measure (Piece d)))
      (X := fun _ => id) (fun _ => measurable_id)
  have he : IndepFun U V (tapes B) :=
    hx.indepFun_set S T (disjoint_left.mpr fun i hs ht =>
      not_lt_of_ge (show k ≤ i from ht) (show i < k from hs))
      (fun i => measurable_pi_apply i)
  have ha : U ⁻¹' P = stitch ⁻¹' A := by
    ext w
    exact hA.2 (stitch (fill k (U w))) (stitch w)
      (stitch_past fun i hi => by simp [fill,hi,U])
  let W (w : Tape d) (j : ℕ) := w (k+j)
  have hw : Measurable W := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hb : (tapes B).map W = tapes B :=
    Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ => (B : Measure (Piece d))) (f := fun j => k+j)
      (fun _ _ h => Nat.add_left_cancel h)
  have ht : tapes B (V ⁻¹' Q') = Law B D := by
    change tapes B (W ⁻¹' (stitch ⁻¹' D)) = _
    rw [← Measure.map_apply hw (hD.preimage (stitch_meas (d := d))),hb,Law,Measure.map_apply (stitch_meas (d := d)) hD]
  have hu : stitch ⁻¹' ((fun x => shift x k) ⁻¹' D) = V ⁻¹' Q' := by
    ext w
    change shift (stitch w) k ∈ D ↔ stitch (fun i => w (k+i)) ∈ D
    rw [shift_stitch]
  have hf := (indepFun_iff_measure_inter_preimage_eq_mul.mp he) P Q' hp hq
  rw [ha,ht] at hf
  have hm : Measurable (fun x : Path d => shift x k) :=
    shift_meas (X := id) measurable_id (measurable_const (a := (k:ℝ≥0)))
  have hd := hD.preimage hm
  rw [Law,Measure.map_apply (stitch_meas (d := d)) (hA.1.inter hd),Measure.map_apply (stitch_meas (d := d)) hA.1,
    preimage_inter,hu]
  exact hf

/-- At every deterministic rational time, the recentered infinite
future is independent of every Borel event determined by the prefix. -/
theorem shift_grid (hB : BrownianMesh X μ B) (hN : 0 < N) (k : ℕ) {A D : Set (Path d)}
    (hA : Known ((k:ℝ≥0)/N) A) (hD : MeasurableSet D) :
    Law B (A ∩ (fun x => shift x ((k:ℝ≥0)/N)) ⁻¹' D) = Law B A * Law B D := by
  have hn : (0:ℝ≥0) < N := by positivity
  have hs : Known k (scale N ⁻¹' A) := by
    refine ⟨hA.1.preimage (scale_meas (d := d) _),fun x y he => hA.2 _ _ ?_⟩
    intro t ht
    rw [scale_apply,scale_apply,he _ (by rw [mul_comm];exact (le_div_iff₀ hn).mp ht)]
  have he : (fun x : Path d => shift x ((k:ℝ≥0)/N)) ∘ scale N =
      scale N ∘ (fun x => shift x k) := by
    funext x
    apply ContinuousMap.ext
    intro t
    simp only [Function.comp_apply,shift_apply,scale_apply,smul_sub,mul_add,
      mul_div_cancel₀ _ hn.ne']
  have hm : Measurable (fun x : Path d => shift x ((k:ℝ≥0)/N)) :=
    shift_meas (X := id) measurable_id (measurable_const (a := (k:ℝ≥0)/N))
  have hmap (E : Set (Path d)) (hE : MeasurableSet E) : Law B (scale N ⁻¹' E) = Law B E := by
    rw [← Measure.map_apply (scale_meas (d := d) _) hE,scale_integer hB hN]
  rw [← hmap _ (hA.1.inter (hD.preimage hm)),preimage_inter,← preimage_comp,he,
    preimage_comp,shift_integer B k hs (hD.preimage (scale_meas (d := d) _)),hmap A hA.1,hmap D hD]

end

section

/-- A common finite law on continuous paths passes to pointwise
limits in path space by bounded continuous tests. -/
theorem map_limit {P T : Measure (Path d)} [IsFiniteMeasure P] [IsFiniteMeasure T]
    {f : Path d → Path d} {g : ℕ → Path d → Path d}
    (hf : Measurable f) (hg : ∀ n, Measurable (g n))
    (hm : ∀ᶠ n in atTop, P.map (g n) = T)
    (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    P.map f = T := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun H => ?_
  have hH := H.continuous.measurable
  have he : Tendsto (fun n => ∫ x, H (g n x) ∂P) atTop (𝓝 (∫ x, H (f x) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖H‖)
      (fun n => (hH.comp (hg n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun n => ae_of_all _ fun x => H.norm_coe_le_norm _
    · exact ae_of_all _ fun x => H.continuous.continuousAt.tendsto.comp (ht x)
  rw [integral_map hf.aemeasurable hH.aestronglyMeasurable]
  refine tendsto_nhds_unique he (tendsto_const_nhds.congr' ?_)
  filter_upwards [hm] with n hn
  rw [← hn,integral_map (hg n).aemeasurable hH.aestronglyMeasurable]

def grid (N : ℕ) (s : ℝ≥0) : ℕ := ⌈(N:ℝ)*(s:ℝ)⌉₊
def roundUp (N : ℕ) (s : ℝ≥0) := (grid N s : ℝ≥0)/N

theorem grid_meas (N : ℕ) : Measurable (grid N) :=
  Nat.measurable_ceil.comp (show Measurable (fun s : ℝ≥0 => (N:ℝ)*(s:ℝ)) from by fun_prop)

theorem roundUp_meas (N : ℕ) : Measurable (roundUp N) :=
  (measurable_of_countable (fun k : ℕ => (k:ℝ≥0)/N)).comp (grid_meas N)

theorem grid_le {N : ℕ} (hN : 0 < N) (s : ℝ≥0) (k : ℕ) :
    grid N s ≤ k ↔ s ≤ (k:ℝ≥0)/N := by
  rw [grid,Nat.ceil_le,le_div_iff₀ (by positivity)]
  rw [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_natCast,mul_comm]

theorem roundUp_lim (s : ℝ≥0) : Tendsto (fun N => roundUp N s) atTop (𝓝 s) := by
  apply NNReal.tendsto_coe.mp
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (s:ℝ)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hn
    exact NNReal.coe_le_coe.mpr ((grid_le hn s _).mp le_rfl)
  · filter_upwards [eventually_gt_atTop 0] with N hn
    change (↑(roundUp N s) : ℝ) ≤ s + 1/(N:ℝ)
    rw [roundUp,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_natCast,
      div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    have he : (grid N s : ℝ) < (N:ℝ)*s + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith

end

section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)} {N : ℕ}

theorem scale_continuousAt {r : ℝ≥0} (hr : 0 < r) (x : Path d) :
    ContinuousAt (fun s => scale s x) r := by
  let f (s : ℝ≥0) : Path d :=
    ⟨fun t => x (s*t), by
      have hh : Continuous (fun t : ℝ≥0 => s*t) :=
        (show Continuous (fun _ : ℝ≥0 => s) from continuous_const).mul continuous_id
      exact x.continuous.comp hh⟩
  have hf : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact x.continuous.comp (continuous_fst.mul continuous_snd)
  have hc : Continuous (fun t : ℝ≥0 => √(t:ℝ)) :=
    Real.continuous_sqrt.comp continuous_subtype_val
  have hp : √(r:ℝ) ≠ 0 := by positivity
  change ContinuousAt ((fun t : ℝ≥0 => (√(t:ℝ))⁻¹) • f) r
  exact (hc.continuousAt.inv₀ hp).smul hf.continuousAt

theorem scale_map (hB : BrownianMesh X μ B) {r : ℝ≥0} (hr : 0 < r) :
    (Law B).map (scale r) = Law B := by
  refine map_limit (g := fun n => scale (roundUp n r)) (scale_meas (d := d) _)
    (fun _ => scale_meas (d := d) _) ?_ (fun x => (scale_continuousAt hr x).tendsto.comp
      (roundUp_lim r))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact scale_ratio hB (Nat.ceil_pos.mpr (by positivity)) hn

def normWindow (r : ℝ≥0) (x : Path d) : Piece d where
  toFun t := scale r x (time t)
  continuous_toFun := (scale r x).continuous.comp time_continuous

theorem normWindow_apply (r : ℝ≥0) (x : Path d) (t : ↥unitInterval) :
    normWindow r x t = (√(r:ℝ))⁻¹ • x (r*time t) := rfl

theorem normWindow_meas (r : ℝ≥0) : Measurable (normWindow (d := d) r) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (continuous_eval_const (time t)).measurable.comp (scale_meas (d := d) r)

theorem unit_map (hB : BrownianMesh X μ B) :
    (Law B).map (normWindow 1) = (B : Measure (Piece d)) := by
  have he : normWindow 1 ∘ stitch =ᵐ[tapes B] fun w => w 0 := by
    have hu : ∀ᵐ w ∂tapes B, w 0 0 = 0 :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => (B : Measure (Piece d))) 0).quasiMeasurePreserving.ae
        hB.start
    filter_upwards [hu] with w hw
    apply ContinuousMap.ext
    intro t
    change scale 1 (stitch w) (time t) = w 0 t
    have hs := stitch_cell w 0 t
    simpa [hw] using hs
  rw [Law,Measure.map_map (normWindow_meas (d := d) _) (stitch_meas (d := d)),Measure.map_congr he,tapes,
    Measure.infinitePi_map_eval]

theorem normWindow_law (hB : BrownianMesh X μ B) {r : ℝ≥0} (hr : 0 < r) :
    HasLaw (normWindow r) (B : Measure (Piece d)) (Law B) := by
  refine ⟨(normWindow_meas (d := d) _).aemeasurable,?_⟩
  have he : normWindow (d := d) r = normWindow 1 ∘ scale r := by
    funext x
    apply ContinuousMap.ext
    intro t
    change scale r x (time t) = scale 1 (scale r x) (time t)
    rw [scale_one]
  rw [he,← Measure.map_map (normWindow_meas (d := d) _) (scale_meas (d := d) _),scale_map hB hr,unit_map hB]

end

section

/-- A stop may be infinite. All future assertions are restricted
to finite stops, so no artificial default time contributes. -/
structure Stop (τ : Path d → ℝ≥0∞) : Prop where
  meas : Measurable τ
  known : ∀ s : ℝ≥0, Known s {x | τ x ≤ s}

variable {τ : Path d → ℝ≥0∞} {F : Set (VectorD d)} {x y : Path d}

theorem Stop.equal_of_agree (h : Stop τ) (hx : τ x ≠ ∞)
    (he : Agree (τ x).toNNReal x y) : τ y = τ x := by
  have hy : τ y ≤ (τ x).toNNReal :=
    (h.known _).2 x y he |>.mp (ENNReal.coe_toNNReal hx).symm.le
  have hy' : τ y ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hy
  have ht : (τ y).toNNReal ≤ (τ x).toNNReal := ENNReal.coe_le_coe.mp
    ((ENNReal.coe_toNNReal hy').le.trans hy)
  have hl : τ x ≤ (τ y).toNNReal :=
    ((h.known _).2 x y (fun t hte => he t (hte.trans ht))).mpr
      (ENNReal.coe_toNNReal hy').symm.le
  exact le_antisymm (hy.trans (ENNReal.coe_toNNReal hx).le)
    (hl.trans (ENNReal.coe_toNNReal hy').le)

def Legal (τ : Path d → ℝ≥0∞) {E : Type*} [MeasurableSpace E] (g : Path d → E) : Prop :=
  Measurable g ∧ ∀ x y, τ x ≠ ∞ → Agree (τ x).toNNReal x y → g x = g y

def fresh (τ : Path d → ℝ≥0∞) (x : Path d) := shift x (τ x).toNNReal

theorem fresh_meas (ht : Stop τ) : Measurable (fresh τ) :=
  shift_meas measurable_id (ENNReal.measurable_toNNReal.comp ht.meas)

def hit (F : Set (VectorD d)) (x : Path d) : ℝ≥0∞ :=
  ⨅ t : ℝ≥0, ⨅ (_ : x t ∈ F), (t : ℝ≥0∞)

theorem hit_le {t : ℝ≥0} (ht : x t ∈ F) : hit F x ≤ t :=
  iInf_le_of_le t (iInf_le_of_le ht le_rfl)

theorem hit_mem (hF : IsClosed F) (hx : hit F x ≠ ∞) : x (hit F x).toNNReal ∈ F := by
  have hn : (x ⁻¹' F).Nonempty := by
    by_contra he
    apply hx
    refine top_unique (le_iInf fun t => le_iInf fun ht => ?_)
    exact (he ⟨t,ht⟩).elim
  have hb : BddBelow (x ⁻¹' F) := ⟨0,fun _ _ => bot_le⟩
  have hh := (hF.preimage x.continuous).csInf_mem hn hb
  have he : hit F x = (sInf (x ⁻¹' F) : ℝ≥0) :=
    le_antisymm (hit_le hh) (le_iInf fun _ => le_iInf fun ht =>
      ENNReal.coe_le_coe.mpr (csInf_le hb ht))
  rw [he,ENNReal.toNNReal_coe]
  exact hh

theorem hit_le_iff (hF : IsClosed F) (x : Path d) (s : ℝ≥0) :
    hit F x ≤ s ↔ ∃ t ≤ s, x t ∈ F := by
  constructor
  · intro h
    have hn := ne_top_of_le_ne_top ENNReal.coe_ne_top h
    exact ⟨_,ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hn).le.trans h),hit_mem hF hn⟩
  · rintro ⟨t,ht,hx⟩
    exact (hit_le hx).trans (ENNReal.coe_le_coe.mpr ht)

theorem hit_closed (hF : IsClosed F) (s : ℝ≥0) : IsClosed {x | hit F x ≤ s} := by
  let f (z : Path d × ↥(Iic s)) := z.1 z.2
  have hf : Continuous f := by unfold f; fun_prop
  have he : {x | hit F x ≤ s} = Prod.fst '' (f ⁻¹' F) := by
    ext x
    rw [mem_ofPred_eq,hit_le_iff hF]
    constructor
    · rintro ⟨t,ht,hx⟩
      exact ⟨(x,⟨t,ht⟩),hx,rfl⟩
    · rintro ⟨⟨y,t⟩,hy,rfl⟩
      exact ⟨t,t.property,hy⟩
  rw [he]
  have hi : Iic s = Icc 0 s := by
    ext t
    exact ⟨fun h => ⟨bot_le,h⟩,fun h => h.2⟩
  let : CompactSpace ↥(Iic s) := by rw [hi]; infer_instance
  exact isClosedMap_fst_of_compactSpace _ (hF.preimage hf)

theorem hit_stop (hF : IsClosed F) : Stop (hit F) := by
  constructor
  · apply measurable_of_Iic
    intro t
    by_cases h : t = ∞
    · simp [h]
    · rw [← ENNReal.coe_toNNReal h]
      exact (hit_closed hF _).measurableSet
  · intro s
    refine ⟨(hit_closed hF _).measurableSet,fun x y he => ?_⟩
    simp only [mem_ofPred_eq,hit_le_iff hF]
    exact exists_congr fun t => and_congr_right fun ht => by rw [he t ht]

end

section

open scoped Function

variable {τ : Path d → ℝ≥0∞} {A D : Set (Path d)} {N : ℕ}

/-- Only successes of a stopped trial are included in A. Such success
must occur in finite time, and be decided by the then-observed path. -/
def Decided (τ : Path d → ℝ≥0∞) (A : Set (Path d)) : Prop :=
  MeasurableSet A ∧ ∀ x ∈ A, τ x ≠ ∞ ∧ ∀ y, Agree (τ x).toNNReal x y → y ∈ A

def atom (τ : Path d → ℝ≥0∞) (A : Set (Path d)) (N k : ℕ) :=
  A ∩ {x | grid N (τ x).toNNReal = k}

theorem atom_known (ht : Stop τ) (ha : Decided τ A) (hn : 0 < N) (k : ℕ) :
    Known ((k:ℝ≥0)/N) (atom τ A N k) := by
  have he {x y : Path d} (hx : x ∈ atom τ A N k) (h : Agree ((k:ℝ≥0)/N) x y) :
      y ∈ atom τ A N k := by
    obtain ⟨hf,hs⟩ := ha.2 x hx.1
    have hg : grid N (τ x).toNNReal = k := hx.2
    have hu := (grid_le hn (τ x).toNNReal k).mp hg.le
    have hh : Agree (τ x).toNNReal x y := fun t h' => h t (h'.trans hu)
    refine ⟨hs y hh,?_⟩
    change grid N (τ y).toNNReal = k
    rw [ht.equal_of_agree hf hh]
    exact hg
  exact ⟨ha.1.inter (measurableSet_eq_fun
    ((grid_meas N).comp (ENNReal.measurable_toNNReal.comp ht.meas)) measurable_const),
    fun _ _ h => ⟨fun hx => he hx h,fun hy => he hy (fun t ht' => (h t ht').symm)⟩⟩

theorem atom_sum (P : Measure (Path d)) (ht : Stop τ) (ha : MeasurableSet A) (N : ℕ) :
    P A = ∑' k, P (atom τ A N k) := by
  have he : A = ⋃ k, atom τ A N k := by
    ext x
    simp [atom]
  have hd : Pairwise (Disjoint on (atom τ A N)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    have h₁ : grid N (τ x).toNNReal = i := hi.2
    have h₂ : grid N (τ x).toNNReal = j := hj.2
    exact hij (h₁.symm.trans h₂)
  exact (congrArg P he).trans (measure_iUnion hd fun _ => ha.inter
    (measurableSet_eq_fun ((grid_meas N).comp
      (ENNReal.measurable_toNNReal.comp ht.meas)) measurable_const))

def rounded (τ : Path d → ℝ≥0∞) (N : ℕ) (x : Path d) := shift x (roundUp N (τ x).toNNReal)

theorem rounded_meas (ht : Stop τ) (N : ℕ) : Measurable (rounded τ N) :=
  shift_meas measurable_id ((roundUp_meas N).comp (ENNReal.measurable_toNNReal.comp ht.meas))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)}

theorem rounded_map (hB : BrownianMesh X μ B) (ht : Stop τ)
    (ha : Decided τ A) (hn : 0 < N) :
    ((Law B).restrict A).map (rounded τ N) = Law B A • Law B := by
  ext D hD
  rw [Measure.map_apply (rounded_meas ht N) hD,
    Measure.restrict_apply (hD.preimage (rounded_meas ht N)),inter_comm,
    Measure.smul_apply,smul_eq_mul,atom_sum (Law B) ht ha.1 N,← ENNReal.tsum_mul_right,
    atom_sum (Law B) ht (ha.1.inter (hD.preimage (rounded_meas ht N))) N]
  refine tsum_congr fun k => ?_
  have he : atom τ (A ∩ rounded τ N ⁻¹' D) N k =
      atom τ A N k ∩ (fun x => shift x ((k:ℝ≥0)/N)) ⁻¹' D := by
    ext x
    by_cases h : grid N (τ x).toNNReal = k <;>
      simp [atom,h,rounded,roundUp]
  rw [he]
  exact shift_grid hB hn k (atom_known ht ha hn k) hD

/-- Eventwise restart on the entire continuous future. No division by
the probability of A, and no global finiteness hypothesis on the stop. -/
theorem restart_map (hB : BrownianMesh X μ B) (ht : Stop τ) (ha : Decided τ A) :
    ((Law B).restrict A).map (fresh τ) = Law B A • Law B := by
  let : IsFiniteMeasure (Law B A • Law B) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]; exact measure_lt_top _ _⟩
  refine map_limit (fresh_meas ht) (rounded_meas ht)
    ((eventually_gt_atTop 0).mono fun _ hn => rounded_map hB ht ha hn) ?_
  intro x
  have he : Tendsto (fun n => (x,roundUp n (τ x).toNNReal)) atTop
      (𝓝 (x,(τ x).toNNReal)) :=
    (tendsto_const_nhds (x := x)).prodMk_nhds (roundUp_lim (τ x).toNNReal)
  exact ((shift_continuous (d := d)).tendsto _).comp he

theorem restart (hB : BrownianMesh X μ B) (ht : Stop τ)
    (ha : Decided τ A) (hD : MeasurableSet D) :
    Law B (A ∩ fresh τ ⁻¹' D) = Law B A * Law B D := by
  have he := congrArg (fun P : Measure (Path d) => P D) (restart_map hB ht ha)
  change ((Law B).restrict A).map (fresh τ) D = (Law B A • Law B) D at he
  rwa [Measure.map_apply (fresh_meas ht) hD,Measure.restrict_apply
    (hD.preimage (fresh_meas ht)),inter_comm,Measure.smul_apply,smul_eq_mul] at he

end

section

variable {τ σ : Path d → ℝ≥0∞} {A : Set (Path d)} {E : Type*} [MeasurableSpace E]

theorem Decided.before (ht : Stop τ) (hs : Stop σ) : Decided τ {x | τ x < σ x} := by
  refine ⟨measurableSet_lt ht.meas hs.meas,?_⟩
  intro x hx
  change τ x < σ x at hx
  have hn := ne_top_of_lt hx
  refine ⟨hn,fun y he => ?_⟩
  change τ y < σ y
  rw [ht.equal_of_agree hn he]
  by_contra! h
  have hu : σ x ≤ (τ x).toNNReal :=
    ((hs.known _).2 x y he).mpr (h.trans (ENNReal.coe_toNNReal hn).symm.le)
  exact hx.not_ge (hu.trans (ENNReal.coe_toNNReal hn).le)

theorem Decided.within {s : ℝ≥0} (ht : Stop τ) :
    Decided τ {x | τ x ≤ s} := by
  refine ⟨(ht.known _).1,fun x hx => ?_⟩
  have hn : τ x ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hx
  refine ⟨hn,fun y he => ?_⟩
  change τ y ≤ s
  rw [ht.equal_of_agree hn he]
  exact hx

theorem Decided.inter {D : Set (Path d)} (ha : Decided τ A) (hd : Decided τ D) :
    Decided τ (A ∩ D) := by
  refine ⟨ha.1.inter hd.1,fun x hx => ?_⟩
  exact ⟨(ha.2 _ hx.1).1,fun y he =>
    ⟨(ha.2 _ hx.1).2 y he,(hd.2 _ hx.2).2 y he⟩⟩

theorem Decided.test {g : Path d → E} {S : Set E} (ha : Decided τ A)
    (hg : Legal τ g) (hs : MeasurableSet S) : Decided τ (A ∩ g ⁻¹' S) := by
  refine ⟨ha.1.inter (hs.preimage hg.1),fun x hx => ?_⟩
  obtain ⟨hf,h⟩ := ha.2 x hx.1
  refine ⟨hf,fun y he => ⟨h y he,?_⟩⟩
  change g y ∈ S
  rw [← hg.2 x y hf he]
  exact hx.2

theorem legal_position (ht : Stop τ) : Legal τ (fun x => x (τ x).toNNReal) := by
  have he : Continuous (fun z : Path d × ℝ≥0 => z.1 z.2) := by fun_prop
  refine ⟨he.measurable.comp
    (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp ht.meas)),?_⟩
  intro x y hx hi
  change x (τ x).toNNReal = y (τ y).toNNReal
  rw [ht.equal_of_agree hx hi]
  exact hi _ le_rfl

theorem const_stop (t : ℝ≥0) : Stop (fun _ : Path d => (t:ℝ≥0∞)) :=
  ⟨measurable_const,fun _ =>
    ⟨measurableSet_le measurable_const measurable_const,fun _ _ _ => Iff.rfl⟩⟩

theorem Known.decided {t : ℝ≥0} (ha : Known t A) : Decided (fun _ => (t:ℝ≥0∞)) A := by
  refine ⟨ha.1,fun x hx => ⟨ENNReal.coe_ne_top,fun y he => ?_⟩⟩
  rw [ENNReal.toNNReal_coe] at he
  exact (ha.2 x y he).mp hx

theorem Stop.survival (ht : Stop τ) (t : ℝ≥0) : Known t {x | (t:ℝ≥0∞) < τ x} := by
  refine ⟨measurableSet_lt measurable_const ht.meas,fun x y he => ?_⟩
  simp only [mem_ofPred_eq,← not_le]
  exact not_congr ((ht.known _).2 x y he)

end

section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)} {N : ℕ}


variable {τ : Path d → ℝ≥0∞} {A : Set (Path d)} {R : ℝ≥0}

theorem restart_window (hB : BrownianMesh X μ B) (ht : Stop τ)
    (ha : Decided τ A) (hR : 0 < R) {D : Set (Piece d)} (hd : MeasurableSet D) :
    Law B (A ∩ (normWindow R ∘ fresh τ) ⁻¹' D) = Law B A * (B : Measure (Piece d)) D := by
  rw [preimage_comp,restart hB ht ha (hd.preimage (normWindow_meas (d := d) _)),
    ← Measure.map_apply (normWindow_meas (d := d) _) hd,(normWindow_law hB hR).map_eq]

theorem restart_joint {E : Type*} [MeasurableSpace E] {g : Path d → E}
    (hB : BrownianMesh X μ B) (ht : Stop τ) (ha : Decided τ A)
    (hR : 0 < R) (hg : Legal τ g) :
    ((Law B).restrict A).map (fun x => (g x,normWindow R (fresh τ x))) =
      (((Law B).restrict A).map g).prod (B : Measure (Piece d)) := by
  have hm : Measurable (fun x => (g x,normWindow R (fresh τ x))) :=
    hg.1.prodMk ((normWindow_meas (d := d) R).comp (fresh_meas ht))
  refine (Measure.prod_eq fun s t hs ht' => ?_).symm
  rw [Measure.map_apply hm (hs.prod ht'),Measure.restrict_apply ((hs.prod ht').preimage hm),
    Measure.map_apply hg.1 hs,Measure.restrict_apply (hs.preimage hg.1)]
  have he : (fun x => (g x,normWindow R (fresh τ x))) ⁻¹' (s ×ˢ t) ∩ A =
      (A ∩ g ⁻¹' s) ∩ (normWindow R ∘ fresh τ) ⁻¹' t := by
    ext x
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  rw [he,inter_comm (g ⁻¹' s) A]
  exact restart_window hB ht (ha.test hg hs) hR ht'

/-- The tube in the new window can depend on the random position
at the stopping time, even on an event of non-unit probability. -/
theorem restart_lower {G : VectorD d → Set (Piece d)} {p : ℝ}
    (hB : BrownianMesh X μ B) (ht : Stop τ) (ha : Decided τ A)
    (hR : 0 < R) (hG : MeasurableSet {z : VectorD d × (Piece d) | z.2 ∈ G z.1})
    (hp : ∀ x ∈ A, p ≤ (B : Measure (Piece d)).real (G (x (τ x).toNNReal))) :
    p * (Law B).real A ≤ (Law B).real
      {x | x ∈ A ∧ normWindow R (fresh τ x) ∈ G (x (τ x).toNNReal)} := by
  let g (x : Path d) := x (τ x).toNNReal
  let S := {z : VectorD d × (Piece d) | z.2 ∈ G z.1}
  let f (x : Path d) := (g x,normWindow R (fresh τ x))
  have hg : Legal τ g := legal_position ht
  by_cases hn : 0 ≤ p
  · change p * (Law B A).toReal ≤ (Law B (A ∩ f ⁻¹' S)).toReal
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    rw [ENNReal.ofReal_mul hn,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact Restart.continuation_bound ha.1 hg.1 ((normWindow_meas (d := d) R).comp (fresh_meas ht))
      hG (restart_joint hB ht ha hR hg)
      (fun x hx => ENNReal.ofReal_le_of_le_toReal (hp x hx))
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn)
      measureReal_nonneg).trans measureReal_nonneg

end

#print axioms normWindow_law
#print axioms hit_stop
#print axioms restart
#print axioms restart_lower

end
end KiwiLean.P5e.RestartD
