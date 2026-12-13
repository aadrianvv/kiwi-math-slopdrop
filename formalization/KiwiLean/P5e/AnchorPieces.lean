import KiwiLean.P5e.AnchorMeas
import KiwiLean.P5e.RestartPieces
import KiwiLean.P5e.BonusClips
import Mathlib.Tactic.Abel

/-! A reward on a block of pieces is measurable on the product space.
Concatenation reconstructs the original path up to spatial translation,
only on the relevant time window. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory Restart KiwiLean.P5d
open scoped NNReal ENNReal
noncomputable section

def Records (p : Stopped) (x : Path) (s t : ℝ≥0) : Prop :=
  s + p.1 = t ∧ ∀ u ≤ p.1, p.2 u = x (s+u) - x s

def joinParts (p q : Stopped) : Stopped :=
  (p.1+q.1,⟨fun z ↦ p.2 (min z p.1) + q.2 (z-p.1),by fun_prop⟩)

def merge : (k : ℕ) → (Fin k → Stopped) → Stopped
  | 0, _ => (0,0)
  | k+1, w => joinParts (w 0) (merge k (fun i ↦ w i.succ))

def anchoredPay (k : ℕ) (w : Fin k → Stopped) : ℝ :=
  (score (merge k w).2 0 (merge k w).1 : ℝ)

theorem joinParts_meas : Measurable (fun z : Stopped × Stopped ↦ joinParts z.1 z.2) := by
  have h₁ : Measurable (fun z : Stopped × Stopped ↦ z.1.1 + z.2.1) :=
    measurable_fst.fst.add measurable_snd.fst
  have h₂ : Measurable (fun z : Stopped × Stopped ↦ (joinParts z.1 z.2).2) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun z : Stopped × Stopped ↦
      z.1.2 (min t z.1.1) + z.2.2 (t-z.1.1))
    fun_prop
  exact h₁.prodMk h₂

theorem merge_meas (k : ℕ) : Measurable (merge k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hm : Measurable (fun w : Fin (k+1) → Stopped ↦ fun i : Fin k ↦ w i.succ) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    exact joinParts_meas.comp ((measurable_pi_apply 0).prodMk (ih.comp hm))

theorem anchoredPay_meas (k : ℕ) : Measurable (anchoredPay k) :=
  (measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp
    (measurable_score (merge_meas k).snd (s := fun _ ↦ 0) measurable_const (merge_meas k).fst)

theorem anchoredPay_nonneg {k : ℕ} (w : Fin k → Stopped) : 0 ≤ anchoredPay k w :=
  Nat.cast_nonneg _

variable {p q : Stopped} {x : Path} {s t r a b : ℝ≥0} {n : ℕ}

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

theorem Records.coord (h : Records p x s t) (u : ℝ≥0) (hu : u ≤ p.1) (c : Fin 2) :
    x (s+u) c = p.2 u c + x s c := by
  rw [h.2 u hu,Pi.sub_apply,sub_add_cancel]

theorem Records.lift (h : Records p x s t) (ha : Anchored p.2 a b n) (hb : b ≤ p.1) :
    Anchored x (s+a) (s+b) n :=
  ha.reindex (φ := fun u ↦ s+u) (fun _ _ hle ↦ add_le_add le_rfl hle)
    (x s) (fun z _ hz ↦ h.coord z (hz.trans hb))

theorem Records.score_eq (h : Records p x s t) :
    score p.2 0 p.1 = score x s t := by
  apply le_antisymm
  · rcases score_spec p.2 0 p.1 with hz|ha
    · exact hz.le.trans (Nat.zero_le _)
    have hh := h.lift ha le_rfl
    rw [add_zero,h.1] at hh
    exact hh.le_score
  rcases score_spec x s t with hz|ha
  · exact hz.le.trans (Nat.zero_le _)
  have he (z : ℝ≥0) (hs : s ≤ z) (ht : z ≤ t) (c : Fin 2) :
      p.2 (z-s) c = x z c + (-x s) c := by
    have hi : z-s ≤ p.1 := tsub_le_iff_right.mpr (by rw [add_comm,h.1]; exact ht)
    rw [h.2 _ hi,add_tsub_cancel_of_le hs,Pi.sub_apply,Pi.neg_apply,sub_eq_add_neg]
  have hh : Anchored p.2 (s-s) (t-s) (score x s t) :=
    ha.reindex (y := p.2) (φ := fun z ↦ z-s) (fun _ _ hle ↦ tsub_le_tsub_right hle s) (-x s) he
  rw [tsub_self,show t-s=p.1 by rw [← h.1,add_tsub_cancel_left]] at hh
  exact hh.le_score

variable (τ : Path → ℝ≥0∞)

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
      ∀ u ≤ (0:ℝ≥0), (0:VectorD 2) = x (clock τ x s + u) - x (clock τ x s)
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
    reward (parts τ) (anchoredPay k) s x =
      (score x (clock τ x s) (clock τ x (s+k)) : ℝ) :=
  congrArg Nat.cast (records_merge τ hx s k).score_eq

#print axioms anchoredPay_meas
#print axioms reward_score
end
end KiwiLean.P5e.Bonus