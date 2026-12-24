import KiwiLean.S0005.CutRecordTest

/-! S0005. At any observation near the next horizontal level a
transverse motion of fixed positive probability precludes a record.
If time is short the same test prevents reaching the next level. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

namespace Record
variable {x K : ℝ} {i : ℕ} {ω : Ω}

def stop (s : Tick) (x : ℝ) (i : ℕ) := min (time s + gap x i ^ 2) 1

def pulse (K : ℝ) := tube 0 (4*K+1) (1/10)

theorem stop_gt (s : Tick) (hx : x < 0) (i : ℕ) : time s < stop s x i :=
  lt_min (lt_add_of_pos_right _ (sq_pos_of_pos (gap_pos hx i))) (time_mem s).2

theorem pulse_excludes (hx : x < 0) (hk : 0 ≤ K) (s : Tick)
    (hw : ContinuousOn (fun t => W t ω) (Icc (0:ℝ) 1)) (h : ω ∈ enter W x K i s)
    (g : ω ∈ occurs W (time s) (stop s x i) (pulse K)) :
    ω ∉ reaches W x K (i+1) := by
  intro hit
  obtain ⟨r,hr,_,check⟩ := mem_iUnion.mp hit
  rw [gap_succ] at hr
  have d := gap_pos hx i
  have l := (time_mem s).1
  have lt := stop_gt s hx i
  have v : stop s x i ≤ 1 := min_le_right ..
  have A := h.2.1 s le_rfl
  have B := h.1
  have sr : time s < time r := by
    by_contra! h'
    linarith [h.2.1 r h']
  let q := history (segment W (time s) (stop s x i)) 1 ω
  have C : Continuous q := seg_cont hw l lt.le v
  have D {u : ℝ} (hu : u ∈ Icc (time s) (stop s x i)) :
      |(W u ω).re - (W (time s) ω).re| ≤ gap x i * (1/10) := by
    have hu' : (u-time s)/(stop s x i-time s) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr lt.le),
        (div_le_one (sub_pos.mpr lt)).mpr (by linarith [hu.2])⟩
    have H := (tube_criterion C g hu').1
    simp only [zero_mul,sub_zero] at H
    rw [← Complex.sub_re,seg_value W ω lt hu]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul ?_ H (abs_nonneg _) d.le
    rw [Real.sqrt_le_iff]
    exact ⟨d.le,by unfold stop; linarith [min_le_left (time s + gap x i^2) 1]⟩
  have st : stop s x i < time r := by
    by_contra! h'
    linarith [(abs_le.mp (D ⟨sr.le,h'⟩)).1]
  have F : stop s x i = time s + gap x i ^ 2 := by
    apply min_eq_left
    by_contra! h'
    rw [stop,min_eq_right h'.le] at st
    linarith [(time_mem r).2]
  have e := check i s (F ▸ st.le)
  rw [←F] at e
  have L := (le_abs_self _).trans e
  have M := (abs_le.mp (D (u:=stop s x i) ⟨lt.le,le_rfl⟩)).2
  have Z := congrArg Complex.im (seg_end W ω lt)
  have he : Real.sqrt (stop s x i-time s) = gap x i := by
    rw [F,add_sub_cancel_left,Real.sqrt_sq d.le]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,he] at Z
  change _ = gap x i * (q 1).im at Z
  have H := (abs_le.mp (tube_criterion C g (t:=1) ⟨zero_le_one,le_rfl⟩).2).1
  have H' : (4*K+1)-(1/10) ≤ (q 1).im := by linarith
  have I : (W (stop s x i) ω).re + (W (time s) ω).re - 2*x ≤ 3*gap x i := by linarith
  linarith [mul_le_mul_of_nonneg_left H' d.le,mul_le_mul_of_nonneg_left I hk,
    mul_nonneg hk d.le]

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def loss (μ : Measure Ω) (W : ℝ → Ω → ℂ) (K : ℝ) := 1 - mass μ W (pulse K)

theorem loss_mem (h : Brownian μ W) (K : ℝ) : loss μ W K ∈ Ico (0:ℝ) 1 := by
  have p : 0 < mass μ W (pulse K) := tube_pos h _ _ (by norm_num)
  exact ⟨sub_nonneg.mpr (by unfold mass; simp),sub_lt_self _ p⟩

theorem squeeze (h : Brownian μ W) (hx : x < 0) (hk : 0 ≤ K) (s : Tick)
    {A : Set Ω} (m : Past W (time s) A) (sub : A ⊆ enter W x K i s) :
    μ.real (A ∩ reaches W x K (i+1)) ≤ loss μ W K * μ.real A := by
  let B := occurs W (time s) (stop s x i) (pulse K)
  have l := (time_mem s).1
  have u := stop_gt s hx i
  have v : stop s x i ≤ 1 := min_le_right ..
  have mp : MeasurableSet (pulse K) := tube_meas ..
  have mB : MeasurableSet B := (h.segment l u v).history_meas 1 mp
  have e : μ.real (A ∩ B) = μ.real A * mass μ W (pulse K) :=
    (real_indep (h.future_indep l u v) m
      (show MeasurableSet[MeasurableSpace.comap (history (segment W (time s) (stop s x i)) 1)
        inferInstance] B from ⟨_,mp,rfl⟩)).trans
      (congrArg (μ.real A * ·) (occurs_mass h l u v mp))
  have g : μ (A ∩ reaches W x K (i+1)) ≤ μ (A \ B) := by
    apply measure_mono_ae
    filter_upwards [h.continuous] with ω hw hω
    exact ⟨hω.1,fun hb => pulse_excludes hx hk s hw (sub hω.1) hb hω.2⟩
  apply (ENNReal.toReal_mono (measure_ne_top μ _) g).trans
  change μ.real (A \ B) ≤ _
  unfold loss
  linarith [measureReal_inter_add_sdiff (μ:=μ) (s:=A) mB]

end Record
#print axioms Record.squeeze
end KiwiLean.S0005.Cut
