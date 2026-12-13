import KiwiLean.P5e.OrderedMesh
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity

/-! Continuity transfers the entire ordered-hit estimate, without a
modulus of continuity or any theorem on stopping times. Ambient paths
may be extended constantly outside [0,1]. -/
namespace KiwiLean.P5e
open Filter MeasureTheory Real
open scoped Topology
noncomputable section

def sample (N : ℕ) (X : ℝ → Plane) : Trajectory := fun i ↦ X ((i:ℝ)/N)
def index (N : ℕ) (t : ℝ) := ⌊t*N⌋₊

def OrderedOpen (a : ℝ) (k : ℕ) (c : Trajectory) (X : ℝ → Plane) : Prop :=
  ∃ t : ℕ → ℝ, (∀ j ≤ k, 0 ≤ t j) ∧ (∀ j < k, t j < t (j+1)) ∧ t k ≤ 1 ∧
    ∀ j ≤ k, radial (X (t j)-c j) < a

theorem limit_index {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ ↦ (index N t : ℝ)/N) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop

theorem index_le {t : ℝ} (ht : t ≤ 1) (N : ℕ) : index N t ≤ N :=
  (Nat.floor_mono (show t*N ≤ (N:ℝ) from mul_le_of_le_one_left
    (Nat.cast_nonneg N) ht)).trans_eq (Nat.floor_natCast N)

theorem index_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∀ᶠ N in atTop, index N s < index N t := by
  obtain ⟨u,hu,hu'⟩ := exists_between hst
  filter_upwards [(limit_index hs).eventually (gt_mem_nhds hu),
    (limit_index (hs.trans hst.le)).eventually (lt_mem_nhds hu')] with N h₁ h₂
  have hn : (index N s : ℝ)/N < (index N t : ℝ)/N := lt_trans h₁ h₂
  by_contra! h
  exact hn.not_ge (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

theorem OrderedOpen.approx {X : ℝ → Plane} {a : ℝ} {k : ℕ} {c : Trajectory}
    (ho : OrderedOpen a k c X) (hx : Continuous X) :
    ∀ᶠ N in atTop, Ordered a k N c (sample N X) := by
  obtain ⟨t,ht,hs,hn,hc⟩ := ho
  have ht' : ∀ᶠ N in atTop, ∀ j ∈ Finset.range k, index N (t j) < index N (t (j+1)) := by
    refine (eventually_all_finset _).mpr fun j hj ↦ ?_
    exact index_lt (ht j (Finset.mem_range.mp hj).le) (hs j (Finset.mem_range.mp hj))
  have hc' : ∀ᶠ N in atTop, ∀ j ∈ Finset.range (k+1),
      radial (sample N X (index N (t j)) - c j) < a := by
    refine (eventually_all_finset _).mpr fun j hj ↦ ?_
    have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hg : Continuous (fun t ↦ radial (X t - c j)) := by unfold radial; fun_prop
    exact ((hg.tendsto _).comp (limit_index (ht j hj'))).eventually (gt_mem_nhds (hc j hj'))
  filter_upwards [ht',hc'] with N hN hN'
  exact ⟨fun j ↦ index N (t j),fun j hj ↦ hN j (Finset.mem_range.mpr hj),
    index_le hn N,fun j hj ↦ (hN' j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).le⟩

theorem eventual_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set Ω} {U : ℕ → Set Ω} {C : ℝ}
    (hS : ∀ ω ∈ S, ∀ᶠ n in atTop, ω ∈ U n) (hu : ∀ᶠ n in atTop, μ.real (U n) ≤ C) :
    μ.real S ≤ C := by
  let V (n : ℕ) := {ω | ∀ m ≥ n, ω ∈ U m}
  have hm : Monotone V := fun _ _ hab _ hx _ h ↦ hx _ (hab.trans h)
  have he : S ⊆ ⋃ n, V n := fun ω hw ↦ Set.mem_iUnion.mpr (eventually_atTop.1 (hS ω hw))
  have hb (n : ℕ) : μ.real (V n) ≤ C := by
    obtain ⟨m,hm',hm''⟩ := (hu.and (eventually_ge_atTop n)).exists
    exact (measureReal_mono (show V n ⊆ U m from fun _ hv ↦ hv m hm'')
      (measure_ne_top μ _)).trans hm'
  have hc := (measureReal_nonneg (μ := μ) (s := V 0)).trans (hb 0)
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_)
    (ENNReal.toReal_ofReal hc).le
  refine (measure_mono he).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  have h := ENNReal.ofReal_le_ofReal (hb n)
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] at h

theorem continuous_ordered_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ → Plane} {a : ℝ} {k : ℕ} {c : Trajectory}
    (hX : ∀ ω, Continuous (X ω))
    (hG : ∀ N : ℕ, 0 < N → GaussianMesh (N:ℝ)⁻¹ N (sample N ∘ X) μ)
    (ha : 0 < a) (hu : a ≤ 1) (hs : Separated a k c) :
    μ.real {ω | OrderedOpen a k c (X ω)} ≤ exp 1 * (1-drop/budget a)^k := by
  refine eventual_bound (U := fun N ↦ {ω | Ordered a k N c (sample N (X ω))})
    (fun ω hw ↦ OrderedOpen.approx hw (hX ω)) ?_
  filter_upwards [tendsto_inv_atTop_nhds_zero_nat.eventually (gt_mem_nhds ha),
    eventually_gt_atTop 0] with N hN hn
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have H : Mesh a (N:ℝ)⁻¹ N := ⟨inv_pos.mpr hp,hN.le,hu,mul_inv_cancel₀ hp.ne'⟩
  exact H.ordered_bound (hG N hn) hs

#print axioms continuous_ordered_bound
end
end KiwiLean.P5e