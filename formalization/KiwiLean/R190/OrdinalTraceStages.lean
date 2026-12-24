import KiwiLean.R190.TaggedTraceTower
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! # Small continuous ordinal stages of the actual ABK tower -/

namespace KiwiLean.R190.OrdinalTraceStages

open Set Cardinal Ordinal TaggedTraceTower FiniteTriggerHull
open scoped Cardinal

noncomputable section

universe u

variable (α : Type u) [PartialOrder α] [WellQuasiOrderedLE α] [Infinite α]

def threshold : Ordinal.{u} := (Cardinal.mk α).ord

def enumeration : Tagged α ↪ (threshold α).ToType :=
  Classical.choice ((Cardinal.le_def _ _).mp <| by
    rw [threshold, Cardinal.mk_ord_toType]
    exact tagged_mk_le α)

def position (x : Tagged α) : Ordinal.{u} :=
  (Ordinal.ToType.mk.symm (enumeration α x)).1

theorem position_lt (x : Tagged α) : position α x < threshold α := (Ordinal.ToType.mk.symm (enumeration α x)).2

theorem position_injective : Function.Injective (position α) :=
  Subtype.val_injective.comp (Ordinal.ToType.mk.symm.injective.comp (enumeration α).injective)

def seed (a : Ordinal.{u}) : Set (Tagged α) := {x | position α x < a}

def stageTagged (a : Ordinal.{u}) : Set (Tagged α) := hull (rule α) (seed α a)

def stage (a : Ordinal.{u}) (n : ℕ) : Set (Level α n) := slice α (stageTagged α a) n

theorem prefix_mono : Monotone (seed α) := by
  intro a b le x hx
  exact lt_of_lt_of_le hx le

theorem stageTagged_mono : Monotone (stageTagged α) := (hull_mono _).comp (prefix_mono α)

theorem stage_mono (n : ℕ) : Monotone (fun a => stage α a n) :=
  fun _ _ le => preimage_mono (stageTagged_mono α le)

theorem stage_closed (a : Ordinal.{u}) (n : ℕ) :
    TraceClosed (stage α a n) (stage α a (n+1)) :=
  hull_slice_closed α _ n

theorem stage_eq_univ_of_threshold {a : Ordinal.{u}} (ha : threshold α ≤ a) (n : ℕ) :
    stage α a n = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact seed_subset_hull _ _ (lt_of_lt_of_le (position_lt α (tag α n x)) ha)

theorem stages_cover (n : ℕ) (x : Level α n) :
    ∃ a, x ∈ stage α a n := ⟨threshold α, by rw [stage_eq_univ_of_threshold α le_rfl]; trivial⟩

theorem stage_continuous (n : ℕ) {a : Ordinal.{u}} (limit : Order.IsSuccLimit a)
    {x : Level α n} (mem : x ∈ stage α a n) : ∃ b < a, x ∈ stage α b n := by
  let _ : Nonempty (Iio a) := ⟨⟨0, pos_iff_ne_zero.mpr (Ordinal.isSuccLimit_iff.mp limit).1⟩⟩
  have pref : seed α a = ⋃ b : Iio a, seed α (b : Ordinal.{u}) := by
    ext y
    constructor
    · intro hy
      have ht : position α y < a := hy
      refine mem_iUnion.mpr ⟨⟨Order.succ (position α y),limit.succ_lt ht⟩,?_⟩
      change position α y < Order.succ (position α y)
      exact Order.lt_succ_of_le le_rfl
    · intro hy
      obtain ⟨b,hy⟩ := mem_iUnion.mp hy
      exact lt_trans (show position α y < b.1 from hy) (show b.1 < a from b.2)
  have directed : Directed (· ⊆ ·) (fun b : Iio a => seed α (b : Ordinal.{u})) := by
    intro b c
    rcases le_total (b : Ordinal.{u}) (c : Ordinal.{u}) with h | h
    · exact ⟨c, prefix_mono α h, Subset.rfl⟩
    · exact ⟨b, Subset.rfl, prefix_mono α h⟩
  change tag α n x ∈ hull (rule α) (seed α a) at mem
  rw [pref, hull_iUnion_of_directed _ _ directed] at mem
  obtain ⟨b,hb⟩ := mem_iUnion.mp mem
  exact ⟨b,b.2,hb⟩

theorem stage_relative_trace (a : Ordinal.{u}) (n : ℕ) (x : Level α n) :
    ∃ D : CountablyDirectedLowerSet (Level α n),
      D ∈ stage α a (n+1) ∧ x ∈ D ∧
      ∀ z ∈ stage α a n, (z ∈ D ↔ z ≤ x) := by
  obtain ⟨D,inStage,hasX,same⟩ := (stage_closed α a n).exists_projection x
  refine ⟨D,inStage,hasX,?_⟩
  intro z hz
  have eq := Set.ext_iff.mp same z
  change z ∈ (D : Set (Level α n)) ↔ z ≤ x
  simpa only [Set.mem_inter_iff, Set.mem_Iic, hz, and_true] using eq

theorem prefix_mk_le (a : Ordinal.{u}) : #(seed α a) ≤ a.card := by
  have h : Nonempty (seed α a ↪ Iio a) :=
    ⟨⟨fun x => ⟨position α x.1,x.2⟩, fun x y eq =>
      Subtype.ext (position_injective α (show position α x.1 = position α y.1 from
        congrArg (fun o : Iio a => (o : Ordinal.{u})) eq))⟩⟩
  have bound := Cardinal.lift_mk_le'.2 h
  rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lift] at bound
  exact Cardinal.lift_le.mp bound

theorem stage_mk_le (a : Ordinal.{u}) (n : ℕ) : #(stage α a n) ≤ max ℵ₀ a.card := by
  have embed : stage α a n ↪ stageTagged α a :=
    ⟨fun x => ⟨tag α n x.1,x.2⟩, fun _ _ e => Subtype.ext ((tag α n).injective (congrArg Subtype.val e))⟩
  exact (mk_le_of_injective embed.injective).trans
    (hull_cardinal α _ _ (le_max_left _ _) ((prefix_mk_le α a).trans (le_max_right _ _)))

theorem stage_zero_countable (n : ℕ) : (stage α 0 n).Countable := by
  apply Cardinal.mk_le_aleph0_iff.mp
  simpa using stage_mk_le α 0 n

theorem stage_small (unbounded : ℵ₀ < #α) {a : Ordinal.{u}} (ha : a < threshold α)
    (n : ℕ) : #(stage α a n) < #α := by
  apply (stage_mk_le α a n).trans_lt
  exact max_lt unbounded (Cardinal.lt_ord.mp ha)

/-- Every actual birth layer is strictly smaller, including at singular
cardinals. Past the threshold the closed stages have stabilized. -/
theorem stage_succ_layer_small (unbounded : ℵ₀ < #α) (a : Ordinal.{u}) (n : ℕ) :
    #(stage α (Order.succ a) n \ stage α a n : Set (Level α n)) < #α := by
  by_cases ha : a < threshold α
  · have sa : Order.succ a < threshold α := (Cardinal.isSuccLimit_ord unbounded.le).succ_lt ha
    exact (mk_le_mk_of_subset sdiff_subset).trans_lt (stage_small α unbounded sa n)
  · rw [stage_eq_univ_of_threshold α (le_of_not_gt ha) n, Set.sdiff_univ, Cardinal.mk_set_eq_zero_iff.mpr rfl]
    exact aleph0_pos.trans unbounded

end

end KiwiLean.R190.OrdinalTraceStages
