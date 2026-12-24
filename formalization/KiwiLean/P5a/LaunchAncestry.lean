import KiwiLean.P5a.LaunchBound

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

variable {v u : ℕ} {d : ℝ} {w : ℕ → Bool}

/-- A fresh pair at event i survived the end of crossing u. In the
two-clock process there are no intervening events: the next event is
the first exit from either of the two live intervals. -/
def straddles (R : ℝ) (N u i : ℕ) (ω : Tape) :=
  remain (path R N i ω) = u+1 ∧ ¬ live (path R N i ω).1 ∧
  boundary (path R N (i+1) ω) u ∧ live (path R N (i+1) ω).1

def encloses (R : ℝ) (N : ℕ) (w : ℕ → Bool) (v u : ℕ) (x : ℝ) (p : Proposal) :=
  ∀ r : ℕ, v ≤ r → r ≤ u → x-p.1 < site R N w r ∧ site R N w r < x+p.2

/-- Suffix-extreme test on the skeleton word only. -/
def threat (R d : ℝ) (N : ℕ) (w : ℕ → Bool) (k u : ℕ) :=
  {p : Proposal | d < max p.1 p.2 ∧ ∀ r : ℕ, k+1 ≤ r → r ≤ u →
      site R N w (u+1)-R-p.1 < site R N w r ∧
      site R N w r < site R N w (u+1)+R+p.2}

theorem threat_meas (R d : ℝ) (N : ℕ) (w : ℕ → Bool) (k u : ℕ) :
    MeasurableSet (threat R d N w k u) := by
  have he : threat R d N w k u = {p : Proposal | d < max p.1 p.2} ∩
      ⋂ (r : ℕ) (_ : k+1 ≤ r) (_ : r ≤ u),
      {p : Proposal | site R N w (u+1)-R-p.1 < site R N w r ∧
        site R N w r < site R N w (u+1)+R+p.2} := by
    ext p
    simp only [threat,mem_inter_iff,mem_ofPred_eq,mem_iInter]
  rw [he]
  refine (measurableSet_lt measurable_const (measurable_fst.max measurable_snd)).inter ?_
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ =>
      (measurableSet_lt (measurable_const.sub measurable_fst) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_const.add measurable_snd))

theorem pos_boundary (hw : ω ∈ spells R N w) (hj : j ≤ time R N ω)
    (hb : boundary (path R N j ω) v) : pos R N j ω = site R N w v := by
  obtain ⟨h₁,h₂⟩ := boundary_data (R := R) hb
  rw [(tracks hw j hj).2.2,h₁,h₂,add_zero]

theorem update_move (hs : active (path R N i ω)) :
    (path R N (i+1) ω).1 =
      move (obs (path R N i ω) (proposal i ω)) (pos R N (i+1) ω - pos R N i ω) := by
  rw [path,evolve,ite_eq_left hs,pos,Finset.sum_range_succ,pos,add_sub_cancel_left,
    displacement,ite_eq_left hs]
  rfl

theorem live_enclosed {x y : ℝ} (h : live (move p (y-x))) :
    x-p.1 < y ∧ y < x+p.2 := by
  simp only [live,move] at h
  constructor <;> linarith [h.1,h.2]

/-- Trace the single pending observation backwards. Any intervening
event is necessarily a skeleton boundary, even under ties. -/
theorem ancestry (hr : 0 < R) (hp : ∀ i, live (proposal i ω)) (hw : ω ∈ spells R N w)
    (ht : ∃ n, ¬ active (path R N n ω)) (hj : j ≤ time R N ω)
    (hb : boundary (path R N j ω) v) (hl : live (path R N j ω).1) :
    ∃ i u : ℕ, i < j ∧ v ≤ u ∧ u < N ∧ straddles R N u i ω ∧
      (path R N j ω).1 = move (proposal i ω) (pos R N j ω - pos R N i ω) ∧
      encloses R N w v u (pos R N i ω) (proposal i ω) := by
  induction j generalizing v with
  | zero => simp [path,initial,live] at hl
  | succ j ih =>
    have ha : active (path R N j ω) := ((stopping ht).2 j).mpr hj
    have hk : remain (path R N j ω) = v+1 := by
      have hh := (width_next (path_width R N j ω) ha (proposal j ω) (toss j ω)).1
      rw [left_remain ha,← hh]
      exact congrArg Nat.succ hb.2
    have he := update_move ha
    have hpos := pos_boundary hw hj hb
    by_cases h : live (path R N j ω).1
    · have hdead := (path_valid hr N hp j).2.2.resolve_left (not_not.mpr h)
      have hb' : boundary (path R N j ω) (v+1) :=
        ⟨hdead,by rwa [remain,ite_eq_right hdead] at hk⟩
      obtain ⟨i,u,hi,hu,hN,hs,hm,hc⟩ := ih (Nat.le_of_succ_le hj) hb' h
      rw [obs,ite_eq_left h,hm] at he
      have he' : (path R N (j+1) ω).1 =
          move (proposal i ω) (pos R N (j+1) ω - pos R N i ω) := by
        rw [he]
        apply Prod.ext <;> simp only [move] <;> ring
      refine ⟨i,u,hi.trans (Nat.lt_succ_self _),Nat.le_of_succ_le hu,hN,hs,he',?_⟩
      intro r hvr hru
      rcases hvr.eq_or_lt with hrv|hrv
      · subst r
        rw [← hpos]
        exact live_enclosed (he' ▸ hl)
      · exact hc r hrv hru
    · rw [obs,ite_eq_right h] at he
      have hn := (tracks hw j (Nat.le_of_succ_le hj)).2.1
      rw [hk] at hn
      refine ⟨j,v,Nat.lt_succ_self _,le_rfl,hn,⟨hk,h,hb,hl⟩,he,?_⟩
      intro r hvr hrv
      rw [le_antisymm hrv hvr,← hpos]
      exact live_enclosed (he ▸ hl)

theorem unsafe_ancestor (hr : 0 < R) (hp : ∀ i, live (proposal i ω)) (hw : ω ∈ spells R N w)
    (ht : ∃ n, ¬ active (path R N n ω)) (hj : j ≤ time R N ω)
    (hb : boundary (path R N j ω) (k+1)) (hbad : ¬ ready d (path R N j ω)) :
    ∃ u : ℕ, k < u ∧ u < N ∧ ∃ i : ℕ, straddles R N u i ω ∧
      proposal i ω ∈ threat R d N w k u := by
  unfold ready at hbad
  obtain ⟨hl,hd⟩ := not_imp.mp hbad
  obtain ⟨i,u,hi,hu,hN,hs,hm,hc⟩ := ancestry hr hp hw ht hj hb hl
  refine ⟨u,hu,hN,i,hs,?_,?_⟩
  · rw [hm] at hd
    simp only [move,not_le,lt_min_iff] at hd
    have h₁ := le_max_left (proposal i ω).1 (proposal i ω).2
    have h₂ := le_max_right (proposal i ω).1 (proposal i ω).2
    linarith [hd.1,hd.2]
  · have he := (tracks hw i (hi.le.trans hj)).2.2
    rw [hs.1] at he
    have hoff : |offset R (path R N i ω)| ≤ R := by
      by_cases h : live (path R N i ω).2.1
      · exact (flight_edges (path_width _ _ _ _) ⟨rfl,h⟩).2.le
      · rw [offset,ite_eq_right h,abs_zero]; exact hr.le
    intro r h₁ h₂
    obtain ⟨hl',hu'⟩ := hc r h₁ h₂
    obtain ⟨ha,hb'⟩ := abs_le.mp hoff
    constructor <;> linarith

end
end KiwiLean.P5a.Crossing.Dual.Launch