import KiwiLean.P5e.RestartPath
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Monotone

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

/-- A stop may be infinite. All future assertions are restricted
to finite stops, so no artificial default time contributes. -/
structure Stop (τ : Path → ℝ≥0∞) : Prop where
  meas : Measurable τ
  known : ∀ s : ℝ≥0, Known s {x | τ x ≤ s}

variable {τ : Path → ℝ≥0∞} {F : Set (VectorD 2)} {x y : Path}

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

def Legal (τ : Path → ℝ≥0∞) {E : Type*} [MeasurableSpace E] (g : Path → E) : Prop :=
  Measurable g ∧ ∀ x y, τ x ≠ ∞ → Agree (τ x).toNNReal x y → g x = g y

def fresh (τ : Path → ℝ≥0∞) (x : Path) := shift x (τ x).toNNReal

theorem fresh_meas (ht : Stop τ) : Measurable (fresh τ) :=
  shift_meas measurable_id (ENNReal.measurable_toNNReal.comp ht.meas)

def hit (F : Set (VectorD 2)) (x : Path) : ℝ≥0∞ :=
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

theorem hit_le_iff (hF : IsClosed F) (x : Path) (s : ℝ≥0) :
    hit F x ≤ s ↔ ∃ t ≤ s, x t ∈ F := by
  constructor
  · intro h
    have hn := ne_top_of_le_ne_top ENNReal.coe_ne_top h
    exact ⟨_,ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hn).le.trans h),hit_mem hF hn⟩
  · rintro ⟨t,ht,hx⟩
    exact (hit_le hx).trans (ENNReal.coe_le_coe.mpr ht)

theorem hit_closed (hF : IsClosed F) (s : ℝ≥0) : IsClosed {x | hit F x ≤ s} := by
  let f (z : Path × ↥(Iic s)) := z.1 z.2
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

def Q : Set (VectorD 2) := Ici 1
def entrance : Path → ℝ≥0∞ := hit Q

theorem Q_closed : IsClosed Q := isClosed_Ici
theorem entrance_stop : Stop entrance := hit_stop Q_closed

#print axioms hit_stop

end
end KiwiLean.P5e.Restart
