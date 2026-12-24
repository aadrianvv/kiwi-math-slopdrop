import KiwiLean.S0005.CutTube
import KiwiLean.S0005.CutStopping

/-! S0005. Tests before reaching a prescribed horizontal level. A
wedge record forces all the tested pairs of transverse coordinates
to be close while approaching the level. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

namespace Record
open Filter Topology
variable {x K : ℝ} {i : ℕ} {ω : Ω}

abbrev Tick := {q : ℚ // (q:ℝ) ∈ Ico (0:ℝ) 1}
def time (s : Tick) : ℝ := s.val
theorem time_mem (s : Tick) : time s ∈ Ico (0:ℝ) 1 := s.property

theorem time_mono : Monotone time := by
  intro a b h
  change (a.val:ℝ) ≤ b.val
  exact_mod_cast (show a.val ≤ b.val from h)

def gap (x : ℝ) (i : ℕ) := (-x/2) * (1/2:ℝ)^i
theorem gap_pos (hx : x < 0) (i : ℕ) : 0 < gap x i := by
  unfold gap
  have := neg_pos.mpr hx
  positivity

theorem gap_bound (hx : x < 0) (i : ℕ) : x + gap x i < 0 := by
  have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=i)
  unfold gap
  nlinarith

theorem gap_succ (x : ℝ) (i : ℕ) : gap x (i+1) = gap x i / 2 := by
  unfold gap
  rw [pow_succ]
  ring

def checks (W : ℝ → Ω → ℂ) (x K s : ℝ) (ω : Ω) :=
  ∀ (j : ℕ) (u : Tick), time u + gap x j ^ 2 ≤ s →
    |(W (time u + gap x j ^ 2) ω - W (time u) ω).im| ≤
      K * ((W (time u + gap x j ^ 2) ω).re + (W (time u) ω).re - 2*x)

def enter (W : ℝ → Ω → ℂ) (x K : ℝ) (i : ℕ) (s : Tick) : Set Ω :=
  {ω | (W (time s) ω).re < x + gap x i ∧
    (∀ u : Tick, time u ≤ time s → x + 3/4 * gap x i ≤ (W (time u) ω).re) ∧
    checks W x K (time s) ω}

def reaches (W : ℝ → Ω → ℂ) (x K : ℝ) (i : ℕ) := ⋃ s, enter W x K i s

private theorem past_value {s t : ℝ} (ht : t ∈ Icc 0 s) :
    Measurable[MeasurableSpace.comap (history W s) inferInstance] (W t) := by
  have e : W t = (fun ω => history W s ω t) := funext (fun ω => (history_eval ht ω).symm)
  rw [e]
  exact (measurable_pi_apply (X:=fun _ : ℝ => ℂ) t).comp (comap_measurable _)

theorem enter_past (W : ℝ → Ω → ℂ) (x K : ℝ) (i : ℕ) (s : Tick) :
    Past W (time s) (enter W x K i s) := by
  let m := MeasurableSpace.comap (history W (time s)) inferInstance
  have M (t : ℝ) (ht : t ∈ Icc 0 (time s)) : Measurable (W t) := past_value ht
  have a : MeasurableSet {ω | (W (time s) ω).re < x + gap x i} :=
    measurableSet_lt (Complex.continuous_re.measurable.comp
      (M _ ⟨(time_mem s).1,le_rfl⟩)) measurable_const
  have b : MeasurableSet {ω | ∀ u : Tick, time u ≤ time s →
      x + 3/4 * gap x i ≤ (W (time u) ω).re} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun hu =>
      measurableSet_le measurable_const (Complex.continuous_re.measurable.comp
        (M _ ⟨(time_mem u).1,hu⟩))
  have c : MeasurableSet {ω | checks W x K (time s) ω} := by
    simp only [checks,ofPred_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun u =>
      MeasurableSet.iInter fun hu => ?_
    have l := (time_mem u).1
    have r := sq_nonneg (gap x j)
    have f := M (time u) ⟨l,by linarith⟩
    have g := M (time u + gap x j ^ 2) ⟨add_nonneg l r,hu⟩
    apply measurableSet_le <;> fun_prop
  exact a.inter (b.inter c)

theorem reaches_meas [MeasurableSpace Ω] {μ : Measure Ω} (h : Brownian μ W) (x K : ℝ) (i : ℕ) :
    MeasurableSet (reaches W x K i) :=
  MeasurableSet.iUnion (fun s => (enter_past W x K i s).meas h)

private theorem before {f : ℝ → ℝ} {s a b : ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hs : s ∈ Icc (0:ℝ) 1) (h0 : b < f 0) (hl : f s < a) (hab : a < b) :
    ∃ r : Tick, time r ≤ s ∧ f (time r) < b ∧ ∀ u : Tick, time u ≤ time r → a ≤ f (time u) := by
  let S := {t ∈ Icc (0:ℝ) s | f t ≤ a}
  have c : IsCompact S := by
    have m := hf.mono (Icc_subset_Icc le_rfl hs.2)
    exact isCompact_Icc.of_isClosed_subset (m.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic (a:=a))) inter_subset_left
  obtain ⟨t,⟨ht,k⟩,le⟩ := c.exists_isLeast ⟨s,⟨hs.1,le_rfl⟩,hl.le⟩
  have pt : 0 < t := ht.1.lt_of_ne (by rintro rfl; linarith)
  have g := hf t ⟨pt.le,ht.2.trans hs.2⟩
  have f' : Tendsto f (𝓝[<] t) (𝓝 (f t)) := g.tendsto.mono_left (nhdsWithin_le_of_mem
    (by filter_upwards [Ioo_mem_nhdsLT pt] with z hz using ⟨hz.1.le,hz.2.le.trans (ht.2.trans hs.2)⟩))
  obtain ⟨b',hb',hb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (f' (gt_mem_nhds (k.trans_lt hab)))
  obtain ⟨q,hq,qt⟩ := exists_rat_btwn (max_lt hb' pt)
  let r : Tick := ⟨q,((max_lt_iff.mp hq).2).le,qt.trans_le (ht.2.trans hs.2)⟩
  refine ⟨r,qt.le.trans ht.2,hb ⟨(max_lt_iff.mp hq).1,qt⟩,?_⟩
  intro u hu
  by_contra! h
  have hu' : time u < t := hu.trans_lt qt
  exact hu'.not_ge (le ⟨⟨(time_mem u).1,hu'.le.trans ht.2⟩,h.le⟩)

theorem reaches_of_point (hx : x < 0) (i : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hw : ContinuousOn (fun t => W t ω) (Icc (0:ℝ) 1)) (h0 : W 0 ω = 0)
    (low : (W s ω).re < x + 3/4 * gap x i) (ch : checks W x K s ω) :
    ω ∈ reaches W x K i := by
  obtain ⟨r,hr,l,a⟩ := before (Complex.continuous_re.comp_continuousOn hw)
    hs (b:=x+gap x i) (by simpa [h0] using gap_bound hx i) low (by linarith [gap_pos hx i])
  exact mem_iUnion.mpr ⟨r,l,a,fun j u e => ch j u (e.trans hr)⟩

end Record
#print axioms Record.reaches_of_point
end KiwiLean.S0005.Cut
