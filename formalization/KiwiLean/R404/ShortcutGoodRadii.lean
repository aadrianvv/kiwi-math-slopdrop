import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone

/-! R404 SHORTCUTS §5: the exceptional radii for monotone enlargement
have Lebesgue measure zero. The two-radius case uses a measurable
countable test, one-dimensional monotone continuity on lines of
fixed radius sum, and the measure-preserving shear. -/

noncomputable section

open Set Filter MeasureTheory Function
open scoped ENNReal Topology

namespace KiwiLean.R404

def shortcutRadiusOffset (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem shortcutRadiusOffset_pos (n : ℕ) : 0 < shortcutRadiusOffset n := by
  unfold shortcutRadiusOffset
  positivity

theorem tendsto_shortcutRadiusOffset : Tendsto shortcutRadiusOffset atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem antitone_shortcutRadiusOffset : Antitone shortcutRadiusOffset := by
  intro i j h
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

def ShortcutRightGood (f : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ j : ℕ, ∃ n : ℕ, f (r+shortcutRadiusOffset n) < f r+shortcutRadiusOffset j

theorem measurableSet_shortcutRightGood {f : ℝ → ℝ} (hf : Measurable f) :
    MeasurableSet {r | ShortcutRightGood f r} := by
  have H : {r | ShortcutRightGood f r} =
      ⋂ j : ℕ, ⋃ n : ℕ, {r | f (r+shortcutRadiusOffset n) < f r+shortcutRadiusOffset j} := by
    ext r
    simp [ShortcutRightGood]
  rw [H]
  exact MeasurableSet.iInter (fun j => MeasurableSet.iUnion (fun n =>
    measurableSet_lt (hf.comp (measurable_id.add measurable_const)) (hf.add measurable_const)))

theorem shortcutRightGood_of_continuousAt {f : ℝ → ℝ} {r : ℝ} (h : ContinuousAt f r) :
    ShortcutRightGood f r := by
  intro j
  have hT : Tendsto (fun n => r+shortcutRadiusOffset n) atTop (𝓝 r) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_shortcutRadiusOffset
  have H : ∀ᶠ n in atTop, f (r+shortcutRadiusOffset n) < f r+shortcutRadiusOffset j :=
    (h.tendsto.comp hT) (Iio_mem_nhds (lt_add_of_pos_right _ (shortcutRadiusOffset_pos j)))
  exact H.exists

theorem ae_shortcutRightGood {f : ℝ → ℝ} (hf : Monotone f) :
    ∀ᵐ r ∂(volume : Measure ℝ), ShortcutRightGood f r := by
  have hNull := hf.countable_not_continuousAt.measure_zero (volume : Measure ℝ)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hNull] with r hr
  exact shortcutRightGood_of_continuousAt (not_not.mp hr)

theorem ShortcutRightGood.exists_smaller_positive_change {f : ℝ → ℝ} {r : ℝ}
    (h : ShortcutRightGood f r) (hf : Monotone f) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    ∃ t ∈ Ioo (0 : ℝ) d, f (r+t) < f r+ε := by
  have hSmall : ∀ᶠ n in atTop, shortcutRadiusOffset n < min ε d :=
    tendsto_shortcutRadiusOffset (Iio_mem_nhds (lt_min hε hd))
  obtain ⟨j,hj⟩ := hSmall.exists
  change shortcutRadiusOffset j < min ε d at hj
  obtain ⟨n,hn⟩ := h j
  let k := max j n
  have hk₁ : shortcutRadiusOffset k ≤ shortcutRadiusOffset j :=
    antitone_shortcutRadiusOffset (le_max_left _ _)
  have hk₂ : shortcutRadiusOffset k ≤ shortcutRadiusOffset n :=
    antitone_shortcutRadiusOffset (le_max_right _ _)
  exact ⟨_,⟨shortcutRadiusOffset_pos _,(hk₁.trans_lt hj).trans_le (min_le_right _ _)⟩,
    ((hf (add_le_add_right hk₂ r)).trans_lt hn).trans_le
      (add_le_add_right ((hj.trans_le (min_le_left _ _)).le) (f r))⟩

def ShortcutDiagonalGood (f : ℝ × ℝ → ℝ) (r b : ℝ) : Prop :=
  ∀ j : ℕ, ∃ n : ℕ, f (r+shortcutRadiusOffset n,b-shortcutRadiusOffset n) <
    f (r,b)+shortcutRadiusOffset j

theorem measurableSet_shortcutDiagonalGood {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    MeasurableSet {p : ℝ × ℝ | ShortcutDiagonalGood f p.1 p.2} := by
  have H : {p : ℝ × ℝ | ShortcutDiagonalGood f p.1 p.2} =
      ⋂ j : ℕ, ⋃ n : ℕ, {p : ℝ × ℝ | f (p.1+shortcutRadiusOffset n,p.2-shortcutRadiusOffset n) <
        f p+shortcutRadiusOffset j} := by
    ext p
    simp [ShortcutDiagonalGood]
  rw [H]
  exact MeasurableSet.iInter (fun j => MeasurableSet.iUnion (fun n =>
    measurableSet_lt (hf.comp ((measurable_fst.add measurable_const).prodMk
      (measurable_snd.sub measurable_const))) (hf.add measurable_const)))

theorem shortcutDiagonalGood_iff_rightGood_on_sum (f : ℝ × ℝ → ℝ) (r b : ℝ) :
    ShortcutDiagonalGood f r b ↔ ShortcutRightGood (fun t => f (t,r+b-t)) r := by
  simp only [ShortcutDiagonalGood,ShortcutRightGood]
  have H (n : ℕ) : r+b-(r+shortcutRadiusOffset n) = b-shortcutRadiusOffset n := by ring
  simp only [H,show r+b-r = b by ring]

/-- Jointly measurable observable monotone in radial enlargement
along every line of fixed radius sum. Almost every exterior radius
has almost every inner radius good. -/
theorem ae_ae_shortcutDiagonalGood {f : ℝ × ℝ → ℝ} (hMeas : Measurable f)
    (hMono : ∀ c : ℝ, Monotone (fun t : ℝ => f (t,c-t))) :
    ∀ᵐ b ∂(volume : Measure ℝ), ∀ᵐ r ∂(volume : Measure ℝ), ShortcutDiagonalGood f r b := by
  let ν : Measure ℝ := volume
  let S : Set (ℝ × ℝ) := {p | ShortcutDiagonalGood f p.1 p.2}
  let T (p : ℝ × ℝ) := (p.2,p.1-p.2)
  have hT : MeasurePreserving T (ν.prod ν) (ν.prod ν) := by
    simpa only [T,sub_eq_add_neg,add_comm] using measurePreserving_prod_neg_add_swap ν ν
  have hS : MeasurableSet S := measurableSet_shortcutDiagonalGood hMeas
  have hTS : MeasurableSet (T ⁻¹' S) := hS.preimage hT.measurable
  have hOnShear : ∀ᵐ p ∂ν.prod ν, T p ∈ S := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hTS).2
    exact Eventually.of_forall (fun c =>
      (ae_shortcutRightGood (hMono c)).mono (fun r hr => by
        change ShortcutDiagonalGood f r (c-r)
        exact (shortcutDiagonalGood_iff_rightGood_on_sum f r (c-r)).2 (by
          simpa only [show r+(c-r)=c by ring] using hr)))
  have hProd : ∀ᵐ p ∂ν.prod ν, p ∈ S := by
    rw [← hT.map_eq]
    exact (ae_map_iff hT.measurable.aemeasurable hS).2 hOnShear
  have hBoth : ∀ᵐ r ∂ν, ∀ᵐ b ∂ν, ShortcutDiagonalGood f r b := Measure.ae_ae_of_ae_prod hProd
  exact (Measure.ae_ae_comm hS).mp hBoth

theorem ShortcutDiagonalGood.exists_smaller_positive_change
    {f : ℝ × ℝ → ℝ} {r b : ℝ} (h : ShortcutDiagonalGood f r b)
    (hMono : ∀ c : ℝ, Monotone (fun t : ℝ => f (t,c-t))) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    ∃ t ∈ Ioo (0 : ℝ) d, f (r+t,b-t) < f (r,b)+ε := by
  obtain ⟨t,ht,H⟩ := ((shortcutDiagonalGood_iff_rightGood_on_sum f r b).1 h).exists_smaller_positive_change
    (hMono (r+b)) hε hd
  refine ⟨t,ht,?_⟩
  simpa only [show r+b-(r+t) = b-t by ring,show r+b-r = b by ring] using H

#print axioms ae_shortcutRightGood
#print axioms ae_ae_shortcutDiagonalGood

end KiwiLean.R404
