import KiwiLean.R190.TraceProjection
import KiwiLean.R190.FiniteTriggerHull

/-!
# The actual tagged tower and the ABK closure rules

Levels stay distinct even when underlying objects happen to agree.
A rule is indexed by its level, including for the empty finite test.
-/

namespace KiwiLean.R190.TaggedTraceTower

open Set Cardinal FiniteTriggerHull
open scoped Cardinal

noncomputable section

universe u

structure OrderedLayer where
  Obj : Type u
  order : PartialOrder Obj
  wqo : let _ := order; WellQuasiOrderedLE Obj

attribute [instance] OrderedLayer.order

instance (Z : OrderedLayer) : WellQuasiOrderedLE Z.Obj := Z.wqo

def tower (α : Type u) [PartialOrder α] [WellQuasiOrderedLE α] : ℕ → OrderedLayer.{u}
  | 0 => ⟨α, inferInstance, inferInstance⟩
  | n+1 =>
    let Z := tower α n
    ⟨CountablyDirectedLowerSet Z.Obj, inferInstance, inferInstance⟩

variable (α : Type u) [PartialOrder α] [WellQuasiOrderedLE α]

abbrev Level (n : ℕ) : Type u := (tower α n).Obj
abbrev Tagged : Type u := Σ n, Level α n

def tag (n : ℕ) : Level α n ↪ Tagged α :=
  ⟨Sigma.mk n, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩

def tagNext (n : ℕ) : CountablyDirectedLowerSet (Level α n) ↪ Tagged α :=
  tag α (n+1)

def slice (S : Set (Tagged α)) (n : ℕ) : Set (Level α n) := tag α n ⁻¹' S

theorem level_mk_eq [Infinite α] (n : ℕ) : #(Level α n) = #α := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let _ : Infinite (Level α n) := aleph0_le_mk_iff.mp (ih.symm ▸ aleph0_le_mk α)
    change #(CountablyDirectedLowerSet (Level α n)) = #α
    exact countablyDirectedLowerSet_mk_eq.trans ih

theorem tagged_mk_le [Infinite α] : #(Tagged α) ≤ #α := by
  rw [mk_sigma]
  have first := sum_le_lift_mk_mul_iSup (fun n => #(Level α n))
  simp only [mk_nat, lift_aleph0] at first
  apply first.trans
  apply (mul_le_mul' (aleph0_le_mk α) (ciSup_le fun n => (level_mk_eq α n).le)).trans
  rw [mul_eq_self (aleph0_le_mk α)]

/-- Exactly the next-level determined complement when it is directed,
and the fixed obstruction at the present level otherwise. -/
def additions (n : ℕ) (F : Finset (Level α n)) : Set (Tagged α) := by
  classical
  exact (tagNext α n) '' {D : CountablyDirectedLowerSet (Level α n) |
    (D : Set (Level α n)) = avoidUpperGenerators F} ∪
    ((tag α n) '' (if (avoidUpperGenerators F).Nonempty ∧
      ¬ IsCountablyDirectedSet (avoidUpperGenerators F) then chosenObstruction F else ∅))

theorem additions_countable (n : ℕ) (F : Finset (Level α n)) :
    (additions α n F).Countable := by
  unfold additions
  apply Set.Countable.union
  · apply Set.Countable.image
    apply Set.Subsingleton.countable
    intro x hx y hy
    exact SetLike.coe_injective (hx.trans hy.symm)
  · apply Set.Countable.image
    split
    · rename_i condition
      exact (chosenObstruction_spec condition.2).1
    · exact Set.countable_empty

def rule (n : ℕ) (T : Finset (Tagged α)) : Set (Tagged α) := by
  classical
  exact if h : ∃ F : Finset (Level α n), F.map (tag α n) = T then additions α n h.choose else ∅

theorem rule_countable (n : ℕ) (T : Finset (Tagged α)) : (rule α n T).Countable := by
  unfold rule
  split
  · exact additions_countable α _ _
  · exact Set.countable_empty

theorem rule_at_level (n : ℕ) (F : Finset (Level α n)) :
    rule α n (F.map (tag α n)) = additions α n F := by
  unfold rule
  have found : ∃ T : Finset (Level α n), T.map (tag α n) = F.map (tag α n) := ⟨F,rfl⟩
  rw [dite_eq_left found, show found.choose = F from Finset.map_injective _ found.choose_spec]

theorem closed_slice (S : Set (Tagged α)) (h : IsClosedFor (rule α) S) (n : ℕ) :
    TraceClosed (slice α S n) (slice α S (n+1)) := by
  have mapper (F : Finset (Level α n)) (hF : (F : Set (Level α n)) ⊆ slice α S n) :
      additions α n F ⊆ S := by
    rw [← rule_at_level]
    apply h n
    intro x xm
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp xm
    exact hF hy
  constructor
  · intro F hF D hD
    exact mapper F hF (Or.inl ⟨D,hD,rfl⟩)
  · intro F hF hNonempty hBad x hx
    apply mapper F hF
    right
    exact ⟨x, by simpa only [ite_eq_left (And.intro hNonempty hBad)] using hx, rfl⟩

theorem hull_slice_closed (S : Set (Tagged α)) (n : ℕ) :
    TraceClosed (slice α (hull (rule α) S) n) (slice α (hull (rule α) S) (n+1)) :=
  closed_slice α _ (hull_closed _ _) n

theorem hull_cardinal (S : Set (Tagged α)) (c : Cardinal.{u}) (inf : ℵ₀ ≤ c) (hS : #S ≤ c) :
    #(hull (rule α) S) ≤ c := by
  apply hull_cardinal_le _ _ _ _ inf hS
  intro n T
  have h := rule_countable α n T
  exact Cardinal.mk_le_aleph0_iff.2 h

end

end KiwiLean.R190.TaggedTraceTower
