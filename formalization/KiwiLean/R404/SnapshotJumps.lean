import KiwiLean.R404.GuardZero
import Mathlib.Analysis.Real.Cardinality

/-! # A common parameter for countably many guarded comparisons

Each discrepancy interval in probability is disjoint from all later
ones for the same test. Thus a single real padding works for every
finite test, even when some prescribed tests have positive boundary
mass. Only comparisons at rational paddings are used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Snapshot
open Set Filter MeasureTheory
open scoped ENNReal Topology

def compared (a : ℝ → ℕ → ℝ≥0∞) : Prop :=
  ∀ t u : ℚ, 0 < t → t < u → u < 1 → limsup (a t) atTop ≤ liminf (a u) atTop

def jumps (a : ℝ → ℕ → ℝ≥0∞) : Set ℝ :=
  {t | t ∈ Ioo (0:ℝ) 1 ∧ liminf (a t) atTop < limsup (a t) atTop}

theorem countable_jumps {a : ℝ → ℕ → ℝ≥0∞} (cmp : compared a)
    (mono : MonotoneOn a (Ioo 0 1)) : (jumps a).Countable := by
  let J := fun t => Ioo (liminf (a t) atTop) (limsup (a t) atTop)
  have off {s t : ℝ} (hs : s ∈ jumps a) (ht : t ∈ jumps a) (lt : s < t) :
      Disjoint (J s) (J t) := by
    obtain ⟨u,su,ut⟩ := exists_rat_btwn lt
    obtain ⟨v,uv,vt⟩ := exists_rat_btwn ut
    have pu := hs.1.1.trans su
    have vu := vt.trans ht.1.2
    have cmp' := cmp u v (by exact_mod_cast pu) (by exact_mod_cast uv) (by exact_mod_cast vu)
    have low := mono hs.1 ⟨pu,uv.trans vu⟩ su.le
    have hi := mono ⟨pu.trans uv,vu⟩ ht.1 vt.le
    have sep : limsup (a s) atTop ≤ liminf (a t) atTop :=
      (limsup_le_limsup (Eventually.of_forall low)).trans
        (cmp'.trans (liminf_le_liminf (Eventually.of_forall hi)))
    exact Set.disjoint_left.mpr fun _ l r => not_lt.mpr sep (r.1.trans l.2)
  have pair : (jumps a).PairwiseDisjoint J := by
    intro s hs t ht ne
    exact (lt_or_gt_of_ne ne).elim (off hs ht) (fun h => (off ht hs h).symm)
  exact pair.countable_of_isOpen (fun _ _ => isOpen_Ioo) (fun _ h => nonempty_Ioo.mpr h.2)

theorem one_padding {ι : Type*} [Countable ι] (a : ι → ℝ → ℕ → ℝ≥0∞)
    (cmp : ∀ i, compared (a i)) (mono : ∀ i, MonotoneOn (a i) (Ioo 0 1)) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∀ i, ∃ p, Tendsto (a i t) atTop (𝓝 p) := by
  have count : (⋃ i, jumps (a i)).Countable :=
    countable_iUnion (fun i => countable_jumps (cmp i) (mono i))
  have miss : ¬ Ioo (0:ℝ) 1 ⊆ ⋃ i, jumps (a i) := fun h =>
    not_le.mpr zero_lt_one (Cardinal.Real.Ioo_countable_iff.mp (count.mono h))
  obtain ⟨t,ht,out⟩ := Set.not_subset.mp miss
  refine ⟨t,ht,fun i => ⟨_,tendsto_of_liminf_eq_limsup rfl ?_⟩⟩
  apply le_antisymm _ (liminf_le_limsup ..)
  exact not_lt.mp fun lt => out (mem_iUnion.mpr ⟨i,ht,lt⟩)

#print axioms one_padding
end KiwiLean.R404.Triangular.GPSPlane.Snapshot
