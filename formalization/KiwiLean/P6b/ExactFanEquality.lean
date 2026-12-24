import KiwiLean.P6b.ExactFanBudget
import KiwiLean.P6b.ExactMaximumScores

/-! A single-boundary omission star exactly saturates all its own
per-size terms. For any other omission set the full-size term vanishes. -/
namespace KiwiLean.P6b.Exact
open Finset KiwiLean.P6a
noncomputable section

variable {V : Type} {k n : ℕ} {m : Fin k → ℕ} {D : Support m} {a b : Fin k}

theorem fanTerm_last_zero (n : ℕ) (hd : 0 < D.card) (h : ¬IsFan D) :
    fanTerm n D (D.card-1) = 0 := by
  have he : fanSupports D D.card = ∅ := by
    refine eq_empty_of_forall_notMem fun S hS ↦ ?_
    obtain ⟨hs,hc,hf⟩ := mem_fanSupports.mp hS
    exact h ((eq_of_subset_of_card_le hs hc.symm.le) ▸ hf)
  rw [fanTerm,Nat.sub_add_cancel hd,he,sum_empty]

theorem fanTerm_exact (hn : Fintype.card (Blocks m) = n) (hab : FanBoundary a b)
    (p : Fin (m a)) (T : Finset (Fin (m b))) (q : ℕ) :
    fanTerm n (fan m a b p T) q = starBudget T.card (m a) (m b) q := by
  classical
  let D := fan m a b p T
  have hf : IsFan D := ⟨a,b,p,T,hab,rfl⟩
  have he : fanSupports D (q+1) = D.powersetCard (q+1) := by
    exact filter_true_of_mem (fun _ h ↦ hf.mono (mem_powersetCard.mp h).1)
  have hc : D.card = T.card := card_fan m a b p T
  calc
    _ = ∑ _ ∈ fanSupports D (q+1), 1/((m a:ℝ)*(m b).choose (q+1)) := by
      apply sum_congr rfl
      intro S hS
      obtain ⟨hsub,hq,_⟩ := mem_fanSupports.mp hS
      let U := T.filter (fun j ↦ link m a b p j ∈ S)
      have hh : S = fan m a b p U := by
        ext z
        rw [mem_fan]
        constructor
        · intro hz
          obtain ⟨j,hj,rfl⟩ := mem_fan.mp (hsub hz)
          exact ⟨j,mem_filter.mpr ⟨hj,hz⟩,rfl⟩
        · rintro ⟨j,hj,rfl⟩
          exact (mem_filter.mp hj).2
      rw [hh,card_fan] at hq
      rw [hh,fan_mass hn hab p (card_pos.mp (by omega : 0 < U.card)),hq]
    _ = _ := by
      rw [he,sum_const,card_powersetCard,hc,nsmul_eq_mul,mul_one_div,
        mul_comm (m a:ℝ),← div_div,choose_ratio_desc,starBudget,mul_comm (m a:ℝ),div_div]

variable [Fintype V] [PartialOrder V]

theorem no_nonstar_of_fan (e : Blocks m ≃ V) (hs : ∀ x y, e x < e y → x.1 < y.1)
    (h : IsFan (omissions e)) : usableNonstar e = ∅ := by
  classical
  refine eq_empty_of_forall_notMem fun w hw ↦ ?_
  obtain ⟨hn,σ,hσ⟩ := (mem_filter.mp hw).2
  exact hn (incident_of_fan (h.mono ((assignment_iff_support hs).mp hσ)))

theorem fan_extensions [DecidableEq V] (e : Blocks m ≃ V)
    (hs : ∀ x y, e x < e y → x.1 < y.1)
    (ho : ∀ x y, (x,y) ∈ omissions e → x.1.val + 1 = y.1.val)
    (hab : FanBoundary a b) (p : Fin (m a)) (T : Finset (Fin (m b)))
    (he : omissions e = fan m a b p T) :
    (extensions V:ℝ)/(∏ i, (m i).factorial : ℕ) = 1 + starGain (m a) (m b) T.card := by
  have hf : IsFan (omissions e) := ⟨a,b,p,T,hab,he⟩
  have ht : T.card ≤ m b := by simpa only [Fintype.card_fin] using T.card_le_univ
  rw [extensions_fan_split e hs ho,no_nonstar_of_fan e hs hf,sum_empty,add_zero,he,card_fan]
  simp_rw [fanTerm_exact (Fintype.card_congr e) hab p T]
  exact congrArg (1 + ·) (missing_star_gain ht (m a))

#print axioms fanTerm_last_zero
#print axioms fanTerm_exact
#print axioms fan_extensions
end
end KiwiLean.P6b.Exact
