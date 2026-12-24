import KiwiLean.P5d.SegmentLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Concatenation and rational Brownian scaling in arbitrary finite dimension.
No isotropic, nondegeneracy or plane-specific hypothesis is used. -/
namespace KiwiLean.P5e.RestartD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

section

abbrev Path (d : ℕ) := C(ℝ≥0, VectorD d)
abbrev Piece (d : ℕ) := WalkPath d
abbrev Tape (d : ℕ) := ℕ → Piece d

def time (u : ↥unitInterval) : ℝ≥0 := ⟨u,u.property.1⟩

@[simp] theorem time_coe (u : ↥unitInterval) : (time u : ℝ) = u := rfl
@[simp] theorem time_zero : time 0 = 0 := rfl
@[simp] theorem time_one : time 1 = 1 := rfl

theorem time_continuous : Continuous time := by unfold time; fun_prop

def cut (x : Path d) (i : ℕ) : Piece d where
  toFun u := x (i + time u) - x i
  continuous_toFun := (x.continuous.comp (continuous_const.add time_continuous)).sub
    continuous_const

def shift (x : Path d) (s : ℝ≥0) : Path d where
  toFun t := x (s+t) - x s
  continuous_toFun := (x.continuous.comp (continuous_const.add continuous_id)).sub
    continuous_const

theorem shift_continuous : Continuous (fun z : Path d × ℝ≥0 => shift z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (Path d × ℝ≥0) × ℝ≥0 => z.1.1 (z.1.2 + z.2) - z.1.1 z.1.2)
  fun_prop

theorem shift_meas {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Path d} {S : Ω → ℝ≥0}
    (hX : Measurable X) (hS : Measurable S) :
    Measurable (fun ω => shift (X ω) (S ω)) :=
  (shift_continuous (d := d)).measurable.comp (hX.prodMk hS)

@[simp] theorem shift_apply (x : Path d) (s t : ℝ≥0) : shift x s t = x (s+t)-x s := rfl

theorem shift_add (x : Path d) (s t : ℝ≥0) : shift (shift x s) t = shift x (s+t) := by
  ext u j
  simp [add_assoc]

def Agree (s : ℝ≥0) (x y : Path d) : Prop := ∀ t ≤ s, x t = y t

def Known (s : ℝ≥0) (A : Set (Path d)) : Prop :=
  MeasurableSet A ∧ ∀ x y, Agree s x y → (x ∈ A ↔ y ∈ A)

theorem Known.later {s t : ℝ≥0} {A : Set (Path d)} (h : Known s A) (hst : s ≤ t) :
    Known t A := ⟨h.1,fun x y he => h.2 x y (fun u hu => he u (hu.trans hst))⟩

theorem exists_cell (s : ℝ≥0) : ∃ (i : ℕ) (u : ↥unitInterval), s = i + time u := by
  let i := ⌊(s:ℝ)⌋₊
  have ha : (i:ℝ) ≤ s := Nat.floor_le s.property
  have hb : (s:ℝ) < i+1 := Nat.lt_floor_add_one _
  refine ⟨i,⟨(s:ℝ)-i,sub_nonneg.mpr ha,by linarith⟩,?_⟩
  apply NNReal.eq
  rw [NNReal.coe_add,NNReal.coe_natCast,time_coe]
  change (s:ℝ) = i + ((s:ℝ)-i)
  ring

theorem path_ext {x y : Path d} (h : x 0 = y 0) (hc : ∀ i, cut x i = cut y i) : x = y := by
  have he (i : ℕ) (u : ↥unitInterval) : x (i + time u)-x i = y (i+time u)-y i :=
    DFunLike.congr_fun (hc i) u
  have hi (i : ℕ) : x i = y i := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      have hh := he i 1
      rw [ih,time_one] at hh
      rw [Nat.cast_succ]
      exact sub_left_inj.mp hh
  apply ContinuousMap.ext
  intro t
  obtain ⟨i,u,rfl⟩ := exists_cell t
  have hh := he i u
  rw [hi] at hh
  exact sub_left_inj.mp hh

end

section

/-- Unit intervals concatenate at their common endpoint, even for
input functions that need not start at the origin. -/
def part (w : Tape d) (i : ℕ) (s : ℝ) :=
  w i (Set.projIcc (0:ℝ) 1 zero_le_one (s-i)) - w i 0

def raw (w : Tape d) (s : ℝ) := ∑ i ∈ Finset.range ⌈s⌉₊, part w i s

theorem raw_eq (w : Tape d) {s : ℝ} {n : ℕ} (h : s ≤ n) :
    raw w s = ∑ i ∈ Finset.range n, part w i s := by
  refine Finset.sum_subset (Finset.range_mono (Nat.ceil_le.mpr h)) ?_
  intro i _ hi
  have he : s ≤ i := Nat.ceil_le.mp (le_of_not_gt (fun hl => hi (Finset.mem_range.mpr hl)))
  unfold part
  rw [Set.projIcc_of_le_left _ (sub_nonpos.mpr he)]
  exact sub_self _

theorem raw_continuous (w : Tape d) : Continuous (raw w) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨n,hn⟩ := exists_nat_gt s
  have hc : Continuous (fun t => ∑ i ∈ Finset.range n, part w i t) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((w i).continuous.comp
      (continuous_projIcc.comp (continuous_id.sub continuous_const))).sub continuous_const
  exact hc.continuousAt.congr ((gt_mem_nhds hn).mono fun _ ht => (raw_eq w ht.le).symm)

def stitch (w : Tape d) : Path d where
  toFun t := raw w t
  continuous_toFun := (raw_continuous w).comp continuous_subtype_val

theorem stitch_meas : Measurable (stitch (d := d)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  change Measurable (fun w : Tape d => raw w s)
  unfold raw
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have h (u : ↥unitInterval) : Measurable (fun w : Tape d => w i u) :=
    (continuous_eval_const u).measurable.comp (measurable_pi_apply i)
  exact (h (Set.projIcc (0:ℝ) 1 zero_le_one ((s:ℝ)-i))).sub (h 0)

@[simp] theorem stitch_zero (w : Tape d) : stitch w 0 = 0 := by
  change raw w (0:ℝ) = 0
  simp [raw]

theorem stitch_cell (w : Tape d) (k : ℕ) (u : ↥unitInterval) :
    stitch w (k+time u) =
      (∑ i ∈ Finset.range k, (w i 1 - w i 0)) + (w k u - w k 0) := by
  change raw w ((k + time u : ℝ≥0):ℝ) = _
  rw [NNReal.coe_add,NNReal.coe_natCast,time_coe,
    raw_eq w (n := k+1) (by rw [Nat.cast_add_one]; exact add_le_add le_rfl u.property.2),
    Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have he : (i:ℝ) + 1 ≤ k := by
      exact_mod_cast (show i + 1 ≤ k from Finset.mem_range.mp hi)
    unfold part
    rw [Set.projIcc_of_right_le _ (by linarith [u.property.1])]
    rfl
  · unfold part
    rw [add_sub_cancel_left,Set.projIcc_val]

@[simp] theorem cut_stitch (w : Tape d) (k : ℕ) (u : ↥unitInterval) :
    cut (stitch w) k u = w k u - w k 0 := by
  have hs := stitch_cell w k 0
  simp only [time_zero,add_zero,sub_self] at hs
  change stitch w (k+time u) - stitch w k = _
  rw [stitch_cell,hs,add_sub_cancel_left]

theorem stitch_past {k : ℕ} {w v : Tape d} (h : ∀ i < k, w i = v i) :
    Agree k (stitch w) (stitch v) := by
  intro t ht
  have ht' : (t:ℝ) ≤ k := by exact_mod_cast ht
  change raw w t = raw v t
  rw [raw_eq w ht',raw_eq v ht']
  exact Finset.sum_congr rfl fun i hi => by rw [part,part,h i (Finset.mem_range.mp hi)]

theorem shift_stitch (w : Tape d) (k : ℕ) :
    shift (stitch w) k = stitch (fun i => w (k+i)) := by
  refine path_ext (by simp) fun i => ?_
  apply ContinuousMap.ext
  intro u
  rw [cut_stitch]
  change shift (stitch w) k (i+time u) - shift (stitch w) k i = _
  rw [shift_apply,shift_apply,sub_sub_sub_cancel_right,← add_assoc,← Nat.cast_add]
  exact cut_stitch w (k+i) u

end

section

def tapes (B : ProbabilityMeasure (Piece d)) : Measure (Tape d) :=
  Measure.infinitePi (fun _ : ℕ => (B : Measure (Piece d)))

instance (B : ProbabilityMeasure (Piece d)) : IsProbabilityMeasure (tapes B) := by
  unfold tapes
  infer_instance

def Law (B : ProbabilityMeasure (Piece d)) : Measure (Path d) := (tapes B).map stitch

instance (B : ProbabilityMeasure (Piece d)) : IsProbabilityMeasure (Law B) :=
  (Measure.isProbabilityMeasure_map_iff (stitch_meas (d := d)).aemeasurable).mpr inferInstance

theorem starts (B : ProbabilityMeasure (Piece d)) : ∀ᵐ x ∂Law B, x 0 = 0 := by
  refine (ae_map_iff (stitch_meas (d := d)).aemeasurable
    (measurableSet_eq_fun (continuous_eval_const (0:ℝ≥0)).measurable measurable_const)).mpr ?_
  exact ae_of_all _ stitch_zero

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)} {N : ℕ}

def address (hN : 0 < N) (j : ℕ) : ℕ × Fin N :=
  (j/N,⟨j%N,Nat.mod_lt _ hN⟩)

theorem address_inj (hN : 0 < N) : Function.Injective (address hN) := by
  intro i j he
  have hh : i/N = j/N := congrArg Prod.fst he
  have hr : i%N = j%N := congrArg (fun z => z.2.val) he
  exact (Nat.div_add_mod i N).symm.trans (by rw [hh,hr,Nat.div_add_mod])

def divide (hN : 0 < N) (w : Tape d) : Tape d :=
  fun i => segment hN (address hN i).2 (w (address hN i).1)

theorem divide_meas (hN : 0 < N) : Measurable (divide (d := d) hN) :=
  measurable_pi_iff.mpr fun _ => (segment_measurable hN _).comp (measurable_pi_apply _)

/-- Subdividing every independent unit interval into N normalized
continuous pieces, then traversing them in order, preserves the tape law. -/
theorem divide_map (hB : BrownianMesh X μ B) (hN : 0 < N) :
    (tapes B).map (divide hN) = tapes B := by
  let Y (i : ℕ) (j : Fin N) (w : Tape d) := segment hN j (w i)
  have hy (i : ℕ) (j : Fin N) : Measurable (Y i j) :=
    (segment_measurable hN j).comp (measurable_pi_apply i)
  have hm (i : ℕ) (j : Fin N) : (tapes B).map (Y i j) = (B : Measure (Piece d)) := by
    change (tapes B).map (segment hN j ∘ (fun w : Tape d => w i)) = _
    rw [← Measure.map_map (f := fun w : Tape d => w i) (segment_measurable hN j) (measurable_pi_apply i),tapes,
      Measure.infinitePi_map_eval,hB.segment_map hN]
  have h₁ : iIndepFun (fun i w => (Y i · w)) (tapes B) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (B : Measure (Piece d)))
      (X := fun _ y j => segment hN j y) (fun _ =>
        measurable_pi_iff.mpr (segment_measurable hN))
  have h₂ (i : ℕ) : iIndepFun (Y i) (tapes B) := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hy i j).aemeasurable)).mpr
    change (tapes B).map ((fun x : Piece d => fun j => segment hN j x) ∘
      (fun w : Tape d => w i)) = _
    simp_rw [hm]
    rw [← Measure.map_map (f := fun w : Tape d => w i) (measurable_pi_iff.mpr (segment_measurable hN))
      (measurable_pi_apply i),tapes,Measure.infinitePi_map_eval,
      (hB.segment_law hN).map_eq,Measure.map_id]
  have hi := (iIndepFun_uncurry' (X := Y) hy h₁ h₂).precomp (address_inj hN)
  have he := hi.map_fun_eq_infinitePi_map
    (fun i => hy (address hN i).1 (address hN i).2)
  simp_rw [hm] at he
  exact he

end

section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)} {N : ℕ}

def scale (r : ℝ≥0) (x : Path d) : Path d where
  toFun t := (√(r:ℝ))⁻¹ • x (r*t)
  continuous_toFun := by
    have hc : Continuous (fun t : ℝ≥0 => r*t) :=
      (show Continuous (fun _ : ℝ≥0 => r) from continuous_const).mul continuous_id
    have hx : Continuous (fun t : ℝ≥0 => x (r*t)) := x.continuous.comp hc
    change Continuous (((√(r:ℝ))⁻¹) • (fun t : ℝ≥0 => x (r*t)))
    exact hx.const_smul ((√(r:ℝ))⁻¹)

@[simp] theorem scale_apply (r : ℝ≥0) (x : Path d) (t : ℝ≥0) :
    scale r x t = (√(r:ℝ))⁻¹ • x (r*t) := rfl

theorem scale_meas (r : ℝ≥0) : Measurable (scale (d := d) r) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (((√(r:ℝ))⁻¹) • (fun x : Path d => x (r*t)))
  have hx : Continuous (fun x : Path d => x (r*t)) := continuous_eval_const _
  exact (hx.const_smul ((√(r:ℝ))⁻¹)).measurable

theorem scale_mul (r s : ℝ≥0) (x : Path d) : scale r (scale s x) = scale (r*s) x := by
  apply ContinuousMap.ext
  intro t
  simp only [scale_apply,smul_smul,NNReal.coe_mul,mul_left_comm s r t,mul_assoc]
  rw [Real.sqrt_mul (show 0 ≤ (r:ℝ) from r.property),mul_inv]

@[simp] theorem scale_one (x : Path d) : scale 1 x = x := by
  apply ContinuousMap.ext
  intro t
  simp

theorem addr_time (hN : 0 < N) (i : ℕ) (u : ↥unitInterval) :
    ((N:ℝ≥0)⁻¹) * (i + time u) =
      (address hN i).1 + time (blockTime hN (address hN i).2 u) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have he : (N:ℝ) * ((i/N:ℕ):ℝ) + ((i%N:ℕ):ℝ) = i := by
    exact_mod_cast Nat.div_add_mod i N
  apply NNReal.eq
  simp only [NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_natCast,
    time_coe,blockTime,address]
  field_simp
  linarith

theorem stitch_divide (hN : 0 < N) (w : Tape d) :
    scale ((N:ℝ≥0)⁻¹) (stitch w) = stitch (divide hN w) := by
  refine path_ext (by simp) fun i => ?_
  apply ContinuousMap.ext
  intro u
  rw [cut_stitch]
  let b := (address hN i).2
  let k := (address hN i).1
  have he (v : ↥unitInterval) :
      scale ((N:ℝ≥0)⁻¹) (stitch w) (i + time v) =
        √(N:ℝ) • (stitch w k + (w k (blockTime hN b v) - w k 0)) := by
    have hh := cut_stitch w k (blockTime hN b v)
    change stitch w (k+time (blockTime hN b v)) - stitch w k = _ at hh
    rw [scale_apply,NNReal.coe_inv,NNReal.coe_natCast,Real.sqrt_inv,inv_inv,addr_time hN]
    rw [← hh,add_sub_cancel]
  have h₀ := he 0
  rw [time_zero,add_zero] at h₀
  change scale ((N:ℝ≥0)⁻¹) (stitch w) (i+time u) - scale ((N:ℝ≥0)⁻¹) (stitch w) i =
    √(N:ℝ) • (w k (blockTime hN b u)-w k (blockTime hN b 0)) -
    √(N:ℝ) • (w k (blockTime hN b 0)-w k (blockTime hN b 0))
  rw [he,h₀,← smul_sub,add_sub_add_left_eq_sub,sub_sub_sub_cancel_right,
    sub_self,smul_zero,sub_zero]

theorem scale_reciprocal (hB : BrownianMesh X μ B) (hN : 0 < N) :
    (Law B).map (scale ((N:ℝ≥0)⁻¹)) = Law B := by
  rw [Law,Measure.map_map (scale_meas (d := d) _) (stitch_meas (d := d))]
  have he : scale (d := d) ((N:ℝ≥0)⁻¹) ∘ stitch = stitch ∘ divide hN := funext (stitch_divide hN)
  rw [he,← Measure.map_map (stitch_meas (d := d)) (divide_meas (d := d) hN),divide_map hB]

theorem scale_integer (hB : BrownianMesh X μ B) (hN : 0 < N) :
    (Law B).map (scale (N:ℝ≥0)) = Law B := by
  have he := congrArg (fun ν : Measure (Path d) => ν.map (scale (N:ℝ≥0)))
    (scale_reciprocal hB hN)
  have hn : (N:ℝ≥0) ≠ 0 := by positivity
  change ((Law B).map _).map _ = _ at he
  rw [Measure.map_map (scale_meas (d := d) _) (scale_meas (d := d) _)] at he
  have hc : scale (d := d) (N:ℝ≥0) ∘ scale ((N:ℝ≥0)⁻¹) = id := by
    funext x
    rw [Function.comp_apply,scale_mul,mul_inv_cancel₀ hn,scale_one,id_eq]
  rw [hc,Measure.map_id] at he
  exact he.symm

theorem scale_ratio (hB : BrownianMesh X μ B) {m : ℕ} (hm : 0 < m) (hN : 0 < N) :
    (Law B).map (scale ((m:ℝ≥0)/N)) = Law B := by
  have he : scale (d := d) ((m:ℝ≥0)/N) = scale m ∘ scale ((N:ℝ≥0)⁻¹) := by
    funext x
    rw [Function.comp_apply,scale_mul,div_eq_mul_inv]
  rw [he,← Measure.map_map (scale_meas (d := d) _) (scale_meas (d := d) _),scale_reciprocal hB hN,
    scale_integer hB hm]

end

end
end KiwiLean.P5e.RestartD
