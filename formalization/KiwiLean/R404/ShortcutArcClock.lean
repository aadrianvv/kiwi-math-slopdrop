import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-! R404 SHORTCUTS §4: explicit continuous reparametrization modulo
constant intervals. A convergent series of truncated distances to the
visited prefix yields a scalar clock separating precisely the distinct
values of a path with interval fibers. -/

noncomputable section

open Set Filter Function Metric
open scoped Topology

namespace KiwiLean.R404

section Prefix
variable {T X : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
    [CompactSpace T] [MetricSpace X]

def shortcutPast (g : T → X) (t : T) : Set X := g '' Iic t

omit [TopologicalSpace T] [OrderTopology T] [CompactSpace T] [MetricSpace X] in
theorem shortcutPast_nonempty (g : T → X) (t : T) : (shortcutPast g t).Nonempty :=
  ⟨g t,mem_image_of_mem g le_rfl⟩

theorem isCompact_shortcutPast {g : T → X} (hg : Continuous g) (t : T) :
    IsCompact (shortcutPast g t) :=
  isClosed_Iic.isCompact.image hg

theorem continuous_infDist_shortcutPast {g : T → X} (hg : Continuous g) (z : X) :
    Continuous (fun t => infDist z (shortcutPast g t)) := by
  let f (t u : T) := dist z (g (min t u))
  have hf : Continuous (fun x : T × T => f x.1 x.2) := by
    exact continuous_const.dist (hg.comp (continuous_fst.min continuous_snd))
  have hI : Continuous (fun t => sInf (f t '' (univ : Set T))) :=
    isCompact_univ.continuous_sInf hf
  convert hI using 1
  funext t
  have hEq : f t '' (univ : Set T) = (dist z ·) '' shortcutPast g t := by
    ext d
    constructor
    · rintro ⟨u,_,rfl⟩
      exact ⟨g (min t u),⟨min t u,min_le_left _ _,rfl⟩,rfl⟩
    · rintro ⟨a,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨u,mem_univ _,by dsimp [f]; rw [min_eq_right hu]⟩
  rw [hEq]
  exact ((isGLB_infDist (shortcutPast_nonempty g t)).csInf_eq
    ((shortcutPast_nonempty g t).image _)).symm

def shortcutClockTerm (g : T → X) (z : X) (t : T) : ℝ :=
  1 - min 1 (infDist z (shortcutPast g t))

omit [TopologicalSpace T] [OrderTopology T] [CompactSpace T] in
theorem shortcutClockTerm_nonneg (g : T → X) (z : X) (t : T) :
    0 ≤ shortcutClockTerm g z t :=
  sub_nonneg.mpr (min_le_left _ _)

omit [TopologicalSpace T] [OrderTopology T] [CompactSpace T] in
theorem shortcutClockTerm_le_one (g : T → X) (z : X) (t : T) :
    shortcutClockTerm g z t ≤ 1 :=
  sub_le_self _ (le_min zero_le_one infDist_nonneg)

omit [TopologicalSpace T] [OrderTopology T] [CompactSpace T] in
theorem monotone_shortcutClockTerm (g : T → X) (z : X) :
    Monotone (shortcutClockTerm g z) := by
  intro s t hst
  have hIncl : shortcutPast g s ⊆ shortcutPast g t := image_mono (Iic_subset_Iic.mpr hst)
  exact sub_le_sub_left (min_le_min_left _ (infDist_le_infDist_of_subset hIncl (shortcutPast_nonempty g s))) _

def shortcutClock (g : T → X) (z : ℕ → X) (t : T) : ℝ :=
  ∑' j, (1/2 : ℝ)^j * shortcutClockTerm g (z j) t

omit [TopologicalSpace T] [OrderTopology T] [CompactSpace T] in
private theorem shortcutClock_contribution_bound (g : T → X) (z : ℕ → X) (t : T) (j : ℕ) :
    (1/2 : ℝ)^j * shortcutClockTerm g (z j) t ≤ (1/2 : ℝ)^j := by
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (shortcutClockTerm_le_one g (z j) t)
    (show 0 ≤ (1/2 : ℝ)^j by positivity)

omit [TopologicalSpace T] [OrderTopology T] [CompactSpace T] in
theorem summable_shortcutClock (g : T → X) (z : ℕ → X) (t : T) :
    Summable fun j : ℕ => (1/2 : ℝ)^j * shortcutClockTerm g (z j) t :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (shortcutClockTerm_nonneg _ _ _))
    (shortcutClock_contribution_bound g z t) summable_geometric_two

theorem continuous_shortcutClock {g : T → X} (hg : Continuous g) (z : ℕ → X) :
    Continuous (shortcutClock g z) := by
  unfold shortcutClock
  exact continuous_tsum (fun j => continuous_const.mul (continuous_const.sub
    (continuous_const.min (continuous_infDist_shortcutPast hg (z j))))) summable_geometric_two
    (fun j t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (shortcutClockTerm_nonneg _ _ _))]
      exact shortcutClock_contribution_bound g z t j)

omit [TopologicalSpace T] [OrderTopology T] [CompactSpace T] in
theorem monotone_shortcutClock (g : T → X) (z : ℕ → X) : Monotone (shortcutClock g z) :=
  fun s t hst => (summable_shortcutClock g z s).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (monotone_shortcutClockTerm g (z j) hst) (by positivity))
    (summable_shortcutClock g z t)

theorem shortcutClock_lt_of_notMem_past {g : T → X} (hg : Continuous g)
    {z : ℕ → X} (hz : DenseRange z) {s t : T} (hst : s ≤ t) (h : g t ∉ shortcutPast g s) :
    shortcutClock g z s < shortcutClock g z t := by
  let d := infDist (g t) (shortcutPast g s)
  have hd : 0 < d := ((isCompact_shortcutPast hg s).isClosed.notMem_iff_infDist_pos
    (shortcutPast_nonempty g s)).mp h
  let e := min (d/4) (1/4)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  obtain ⟨j,hj⟩ := hz.exists_dist_lt (g t) he
  have hSJ : d ≤ infDist (z j) (shortcutPast g s)+dist (g t) (z j) := infDist_le_infDist_add_dist
  have hTJ : infDist (z j) (shortcutPast g t) ≤ dist (g t) (z j) := by
    rw [dist_comm]
    exact infDist_le_dist_of_mem (mem_image_of_mem _ le_rfl)
  have hSmall : min 1 (infDist (z j) (shortcutPast g t)) < e :=
    (min_le_right _ _).trans_lt (hTJ.trans_lt hj)
  have hLarge : e ≤ min 1 (infDist (z j) (shortcutPast g s)) := by
    apply le_min ((min_le_right _ _).trans (by norm_num))
    linarith only [hSJ,hj,(min_le_left (d/4) (1/4) : e ≤ d/4),hd]
  exact Summable.tsum_lt_tsum_of_nonneg
    (fun i => mul_nonneg (by positivity) (shortcutClockTerm_nonneg _ _ _))
    (fun i => mul_le_mul_of_nonneg_left (monotone_shortcutClockTerm g (z i) hst) (by positivity))
    (mul_lt_mul_of_pos_left (sub_lt_sub_left (hSmall.trans_le hLarge) _) (by positivity))
    (summable_shortcutClock g z t)

theorem shortcutClock_eq_iff {g : T → X} (hg : Continuous g) {z : ℕ → X} (hz : DenseRange z)
    (hFiber : ∀ {s t u : T}, g s = g t → s ≤ u → u ≤ t → g u = g s)
    (s t : T) :
    shortcutClock g z s = shortcutClock g z t ↔ g s = g t := by
  have H (s t : T) (hst : s ≤ t) :
      shortcutClock g z s = shortcutClock g z t ↔ g s = g t := by
    constructor
    · intro he
      by_contra hn
      have hh : g t ∉ shortcutPast g s := by
        rintro ⟨u,hu,hut⟩
        exact hn ((hFiber hut hu hst).trans hut)
      exact (shortcutClock_lt_of_notMem_past hg hz hst hh).ne he
    · intro he
      have hPast : shortcutPast g s = shortcutPast g t := by
        apply subset_antisymm (image_mono (Iic_subset_Iic.mpr hst))
        rintro y ⟨u,hu,rfl⟩
        rcases le_total u s with H'|H'
        · exact mem_image_of_mem _ H'
        · exact ⟨s,le_rfl,(hFiber he H' hu).symm⟩
      simp only [shortcutClock,shortcutClockTerm,hPast]
  rcases le_total s t with h|h
  · exact H _ _ h
  · exact eq_comm.trans ((H _ _ h).trans eq_comm)

end Prefix

#print axioms continuous_shortcutClock
#print axioms shortcutClock_eq_iff

end KiwiLean.R404
