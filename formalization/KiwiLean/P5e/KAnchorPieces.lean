import KiwiLean.P5e.KAnchorMeas
import KiwiLean.P5e.RestartDIID
import KiwiLean.P5e.BonusClips
import Mathlib.Tactic.Abel

namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD TubeD _root_.KiwiLean.P5e.Squash
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

open Bonus

def Records (p : Stopped d) (x : Path d) (s t : ℝ≥0) : Prop :=
  s + p.1 = t ∧ ∀ u ≤ p.1, p.2 u = x (s+u) - x s

def joinParts (p q : Stopped d) : Stopped d :=
  (p.1+q.1,⟨fun z ↦ p.2 (min z p.1) + q.2 (z-p.1),by fun_prop⟩)

def merge : (k : ℕ) → (Fin k → Stopped d) → Stopped d
  | 0, _ => (0,0)
  | k+1, w => joinParts (w 0) (merge k (fun i ↦ w i.succ))

variable (Q : Direction d)

def anchoredPay (k : ℕ) (w : Fin k → Stopped d) : ℝ :=
  (score Q (merge k w).2 0 (merge k w).1 : ℝ)

theorem joinParts_meas : Measurable (fun z : Stopped d × Stopped d ↦ joinParts z.1 z.2) := by
  have h₁ : Measurable (fun z : Stopped d × Stopped d ↦ z.1.1 + z.2.1) :=
    measurable_fst.fst.add measurable_snd.fst
  have h₂ : Measurable (fun z : Stopped d × Stopped d ↦ (joinParts z.1 z.2).2) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun z : Stopped d × Stopped d ↦
      z.1.2 (min t z.1.1) + z.2.2 (t-z.1.1))
    fun_prop
  exact h₁.prodMk h₂

theorem merge_meas (k : ℕ) : Measurable (merge (d := d) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hm : Measurable (fun w : Fin (k+1) → Stopped d ↦ fun i : Fin k ↦ w i.succ) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    exact (joinParts_meas (d := d)).comp ((measurable_pi_apply 0).prodMk (ih.comp hm))

theorem anchoredPay_meas (k : ℕ) : Measurable (anchoredPay Q k) :=
  (measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp
    (measurable_score Q (merge_meas (d := d) k).snd (s := fun _ ↦ 0) measurable_const (merge_meas (d := d) k).fst)

theorem anchoredPay_nonneg {k : ℕ} (w : Fin k → Stopped d) : 0 ≤ anchoredPay Q k w :=
  Nat.cast_nonneg _

variable {p q : Stopped d} {x : Path d} {s t r a b : ℝ≥0} {n : ℕ}

theorem Records.append (h : Records p x s t) (g : Records q x t r) :
    Records (joinParts p q) x s r := by
  refine ⟨?_,?_⟩
  · change s + (p.1 + q.1) = r
    rw [← add_assoc,h.1,g.1]
  intro z hz
  change z ≤ p.1 + q.1 at hz
  change p.2 (min z p.1) + q.2 (z-p.1) = _
  rcases le_total z p.1 with hle|hle
  · rw [min_eq_left hle,tsub_eq_zero_of_le hle,h.2 z hle,g.2 0 zero_le,
      add_zero,sub_self,add_zero]
  have hi : z - p.1 ≤ q.1 := tsub_le_iff_right.mpr (by rwa [add_comm])
  rw [min_eq_right hle,h.2 p.1 le_rfl,g.2 _ hi,← h.1,add_assoc s p.1,
    add_tsub_cancel_of_le hle]
  abel

theorem Records.coord (h : Records p x s t) (u : ℝ≥0) (hu : u ≤ p.1) :
    x (s+u) = p.2 u + x s := by
  rw [h.2 u hu,sub_add_cancel]

theorem Records.lift {Q : Direction d} (h : Records p x s t) (ha : Anchored Q p.2 a b n) (hb : b ≤ p.1) :
    Anchored Q x (s+a) (s+b) n :=
  ha.reindex (φ := fun u ↦ s+u) (fun _ _ hle ↦ add_le_add le_rfl hle)
    (x s) (fun z _ hz ↦ h.coord z (hz.trans hb))

theorem Records.score_eq (h : Records p x s t) :
    score Q p.2 0 p.1 = score Q x s t := by
  apply le_antisymm
  · rcases score_spec Q p.2 0 p.1 with hz|ha
    · exact hz.le.trans (Nat.zero_le _)
    have hh := h.lift ha le_rfl
    rw [add_zero,h.1] at hh
    exact hh.le_score
  rcases score_spec Q x s t with hz|ha
  · exact hz.le.trans (Nat.zero_le _)
  have he (z : ℝ≥0) (hs : s ≤ z) (ht : z ≤ t) :
      p.2 (z-s) = x z + (-x s) := by
    have hi : z-s ≤ p.1 := tsub_le_iff_right.mpr (by rw [add_comm,h.1]; exact ht)
    rw [h.2 _ hi,add_tsub_cancel_of_le hs,sub_eq_add_neg]
  have hh : Anchored Q p.2 (s-s) (t-s) (score Q x s t) :=
    ha.reindex (y := p.2) (φ := fun z ↦ z-s) (fun _ _ hle ↦ tsub_le_tsub_right hle s) (-x s) he
  rw [tsub_self,show t-s=p.1 by rw [← h.1,add_tsub_cancel_left]] at hh
  exact hh.le_score

variable (τ : Path d → ℝ≥0∞)

theorem records_part (hx : x 0 = 0) (i : ℕ) :
    Records (parts τ i x) x (clock τ x i) (clock τ x (i+1)) := by
  refine ⟨(clock_succ _ _ _).symm,?_⟩
  intro u hu
  rw [parts_path τ x hx,min_eq_left hu]

theorem records_merge (hx : x 0 = 0) (s k : ℕ) :
    Records (merge k (gather (parts τ) s k x)) x (clock τ x s) (clock τ x (s+k)) := by
  induction k generalizing s with
  | zero =>
    change clock τ x s + 0 = clock τ x s ∧
      ∀ u ≤ (0:ℝ≥0), (0:VectorD d) = x (clock τ x s + u) - x (clock τ x s)
    simp
  | succ k ih =>
    have he : (fun i : Fin k ↦ gather (parts τ) s (k+1) x i.succ) =
        gather (parts τ) (s+1) k x := by
      funext i
      unfold gather
      rw [Fin.val_succ,show s + (i.val+1) = s+1+i.val by omega]
    rw [merge,he,show s+(k+1) = s+1+k by omega]
    exact (records_part τ hx s).append (ih (s+1))

theorem reward_score (hx : x 0 = 0) (s k : ℕ) :
    reward (parts τ) (anchoredPay Q k) s x =
      (score Q x (clock τ x s) (clock τ x (s+k)) : ℝ) :=
  congrArg Nat.cast ((records_merge τ hx s k).score_eq Q)

#print axioms reward_score

end
end KiwiLean.P5e.KBonus
