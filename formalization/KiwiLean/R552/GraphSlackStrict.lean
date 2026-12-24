import KiwiLean.R552.LocalSlack
import Mathlib.Tactic.Positivity

/-! # Positivity of the exact slack and its two strict witnesses -/

set_option autoImplicit false

open Set Finset
open scoped BigOperators
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {M : Finset (Sym2 V)} {h : ℕ → ℝ}

private theorem wedge_term_nonneg (hh : Antitone h) (u w : V) :
    0 ≤ (if G.Adj u w then h (freeDegree G M u - 2) - h (freeDegree G M u - 1) else 0) := by
  by_cases hw : G.Adj u w
  · simpa [hw] using sub_nonneg.mpr (hh (show freeDegree G M u - 2 ≤ freeDegree G M u - 1 by omega))
  · simp [hw]

private theorem degree_term_nonneg (hh : Antitone h) (u v : V) :
    0 ≤ ((freeDegree G M v : ℝ) - (freeDegree G M u : ℝ)) *
      (h (freeDegree G M u - 1) - h (freeDegree G M v - 1)) := by
  rcases le_total (freeDegree G M u) (freeDegree G M v) with he | he
  · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast he))
      (sub_nonneg.mpr (hh (Nat.sub_le_sub_right he 1)))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast he))
      (sub_nonpos.mpr (hh (Nat.sub_le_sub_right he 1)))

theorem wedgeCorrection_nonneg (hh : Antitone h) : 0 ≤ wedgeCorrection G M h := by
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun w _ => wedge_term_nonneg G (M := M) hh u w

theorem degreeCorrection_nonneg (hh : Antitone h) : 0 ≤ degreeCorrection G M h := by
  unfold degreeCorrection freeEdgeSum
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => degree_term_nonneg G (M := M) hh u v)

theorem graphSlack_nonneg (hh : Antitone h) : 0 ≤ graphSlack G M h :=
  add_nonneg (wedgeCorrection_nonneg G hh) (degreeCorrection_nonneg G hh)

set_option maxHeartbeats 850000 in
theorem graphSlack_pos_of_triangle {d : ℕ} (hr : G.IsRegularOfDegree d)
    (hh : Antitone h) (hs : ∀ i < d-1, h (i+1) < h i)
    {u v w : V} (hu : u ∈ free M) (hv : v ∈ freeNeighbors G M u)
    (hw : w ∈ (freeNeighbors G M v).erase u) (huw : G.Adj u w) :
    0 < graphSlack G M h := by
  have hw' : w ∈ freeNeighbors G M u := (mem_freeNeighbors G).mpr
    ⟨((mem_freeNeighbors G).mp (Finset.mem_of_mem_erase hw)).1,huw⟩
  have hne := ((mem_freeNeighbors G).mp (Finset.mem_of_mem_erase hw)).2.ne
  have hdeg : 2 ≤ freeDegree G M u := by
    have hz : ({v,w} : Finset V) ⊆ freeNeighbors G M u := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | hs
      · exact hv
      · rw [Finset.mem_singleton.mp hs]
        exact hw'
    simpa [freeDegree,hne] using Finset.card_le_card hz
  have hle := (freeDegree_le G M u).trans_eq (hr.degree_eq u)
  have he : freeDegree G M u - 2 + 1 = freeDegree G M u - 1 := by omega
  have hp := hs (freeDegree G M u - 2) (by omega)
  rw [he] at hp
  have hsmall : h (freeDegree G M u - 2) - h (freeDegree G M u - 1) ≤ wedgeCorrection G M h := by
    unfold wedgeCorrection
    calc
      _ = (if G.Adj u w then h (freeDegree G M u - 2) - h (freeDegree G M u - 1) else 0) := by simp [huw]
      _ ≤ ∑ z ∈ (freeNeighbors G M v).erase u,
          if G.Adj u z then h (freeDegree G M u - 2) - h (freeDegree G M u - 1) else 0 :=
        Finset.single_le_sum (fun z _ => wedge_term_nonneg G (M := M) hh u z) hw
      _ ≤ ∑ y ∈ freeNeighbors G M u, ∑ z ∈ (freeNeighbors G M y).erase u,
          if G.Adj u z then h (freeDegree G M u - 2) - h (freeDegree G M u - 1) else 0 :=
        Finset.single_le_sum
          (f := fun y => ∑ z ∈ (freeNeighbors G M y).erase u,
            if G.Adj u z then h (freeDegree G M u - 2) - h (freeDegree G M u - 1) else 0)
          (fun y _ => Finset.sum_nonneg fun z _ => wedge_term_nonneg G (M := M) hh u z) hv
      _ ≤ _ := Finset.single_le_sum
        (f := fun y => ∑ t ∈ freeNeighbors G M y, ∑ z ∈ (freeNeighbors G M t).erase y,
          if G.Adj y z then h (freeDegree G M y - 2) - h (freeDegree G M y - 1) else 0)
        (fun y _ => Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun z _ =>
          wedge_term_nonneg G (M := M) hh y z) hu
  exact add_pos_of_pos_of_nonneg ((sub_pos.mpr hp).trans_le hsmall) (degreeCorrection_nonneg G hh)

theorem graphSlack_pos_of_degree_lt {d : ℕ} (hr : G.IsRegularOfDegree d)
    (hh : Antitone h) (hs : ∀ i < d-1, h (i+1) < h i)
    {u v : V} (hu : u ∈ free M) (hv : v ∈ freeNeighbors G M u)
    (huv : freeDegree G M u < freeDegree G M v) :
    0 < graphSlack G M h := by
  let a := freeDegree G M u
  let b := freeDegree G M v
  have ha : 0 < a := Finset.card_pos.mpr ⟨v,hv⟩
  have hb : b ≤ d := (freeDegree_le G M v).trans_eq (hr.degree_eq v)
  have hlt : a - 1 < d - 1 := by dsimp [a,b] at *; omega
  have hp : h (b-1) < h (a-1) :=
    (hh (show a-1+1 ≤ b-1 by dsimp [a,b] at *; omega)).trans_lt (hs _ hlt)
  have hsmall : ((b:ℝ)-(a:ℝ)) * (h (a-1)-h (b-1)) ≤
      freeEdgeSum G M (fun u v =>
        ((freeDegree G M v:ℝ)-(freeDegree G M u:ℝ)) *
          (h (freeDegree G M u-1)-h (freeDegree G M v-1))) := by
    unfold freeEdgeSum
    exact le_trans (Finset.single_le_sum (fun v _ => degree_term_nonneg G (M := M) hh u v) hv)
      (Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => degree_term_nonneg G (M := M) hh u v) hu)
  have hm := mul_pos (sub_pos.mpr (by exact_mod_cast huv : (a:ℝ) < b)) (sub_pos.mpr hp)
  exact add_pos_of_nonneg_of_pos (wedgeCorrection_nonneg G hh)
    (mul_pos (by norm_num) (hm.trans_le hsmall))

end KiwiLean.R552
