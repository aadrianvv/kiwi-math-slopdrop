import KiwiLean.P5a.DualPosition
import KiwiLean.P5a.DualWord

/-! The skeleton word really is traced by the common position.
The index counts crossings remaining, including any in progress. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

open Classical in
def remain (s : State) := if live s.2.1 then s.2.2+1 else s.2.2
open Classical in
def offset (R : ℝ) (s : State) := if live s.2.1 then s.2.1.1-R else 0
def width (R : ℝ) (s : State) := live s.2.1 → s.2.1.1+s.2.1.2 = 2*R
def site (R : ℝ) (N : ℕ) (w : ℕ → Bool) (k : ℕ) :=
  ∑ j ∈ Ico k N, if w j then R else -R

variable {R : ℝ} {N : ℕ} {w : ℕ → Bool} {s : State} {ω : Tape}

theorem left_remain (hs : active s) : remain s = left s + 1 := by
  by_cases h : live s.2.1
  · simp [remain,left,h]
  · simp [remain,left,h,Nat.sub_add_cancel (hs.resolve_left h)]

theorem width_next (h : width R s) (hs : active s) (p : Proposal) (t : ℝ) :
    (evolve R s p t).2.2 = left s ∧
    (evolve R s p t).2.1.1 + (evolve R s p t).2.1.2 = 2*R ∧
    offset R s + displacement R s p t = (evolve R s p t).2.1.1 - R := by
  have hw : (sk R s).1 + (sk R s).2 = 2*R := by
    unfold sk
    split
    · exact h (by assumption)
    · simp [two_mul]
  have he : offset R s = (sk R s).1-R := by
    unfold offset sk
    split <;> simp
  rw [evolve,ite_eq_left hs,displacement,ite_eq_left hs,he]
  refine ⟨rfl,?_,?_⟩
  · simp [after,move,hw]
  · simp only [after,move]
    ring

theorem site_step (h : width R s) (hs : active s) (p : Proposal) (t : ℝ)
    (hg : good w s (evolve R s p t)) (hn : remain s ≤ N) :
    width R (evolve R s p t) ∧ remain (evolve R s p t) ≤ N ∧
    site R N w (remain s) + offset R s + displacement R s p t =
      site R N w (remain (evolve R s p t)) + offset R (evolve R s p t) := by
  obtain ⟨hk,hw,he⟩ := width_next h hs p t
  refine ⟨fun _ ↦ hw,?_⟩
  rw [left_remain hs,← hk] at hn ⊢
  let z := evolve R s p t
  by_cases hl : live z.2.1
  · refine ⟨by change remain z ≤ N; rw [remain,ite_eq_left hl]; exact hn,?_⟩
    rw [add_assoc,he,remain,ite_eq_left hl,offset,ite_eq_left hl]
  have hlt : z.2.2 < N := hn
  refine ⟨by change remain z ≤ N; rw [remain,ite_eq_right hl]; exact hlt.le,?_⟩
  have hg' : (if w z.2.2 then z.2.1.2 else z.2.1.1) = 0 :=
    (hg.resolve_left (not_not.mpr hs)).resolve_left hl
  have hsign : z.2.1.1 - R = if w z.2.2 then R else -R := by
    change z.2.1.1 + z.2.1.2 = 2*R at hw
    split <;> split at hg' <;> first | contradiction | linarith
  have hsite : site R N w z.2.2 =
      (if w z.2.2 then R else -R) + site R N w (z.2.2+1) :=
    sum_eq_sum_Ico_succ_bot hlt _
  rw [add_assoc,he,remain,ite_eq_right hl,offset,ite_eq_right hl,add_zero]
  change site R N w (z.2.2+1) + (z.2.1.1-R) = site R N w z.2.2
  rw [hsign,hsite,add_comm]

theorem tracks (h : ω ∈ spells R N w) (i : ℕ) (hi : i ≤ time R N ω) :
    width R (path R N i ω) ∧ remain (path R N i ω) ≤ N ∧
    pos R N i ω = site R N w (remain (path R N i ω)) + offset R (path R N i ω) := by
  induction i with
  | zero => simp [width,path,initial,live,remain,site,offset,pos]
  | succ i ih =>
    have hs : active (path R N i ω) := by
      by_contra hn
      have hh := (stopping (R := R) (N := N) (ω := ω) ⟨i,hn⟩).2 i
      exact hn (hh.mpr hi)
    obtain ⟨hw,hk,he⟩ := ih (Nat.le_of_succ_le hi)
    have hh := site_step hw hs (proposal i ω) (toss i ω) (spells_iff.mp h i) hk
    refine ⟨hh.1,hh.2.1,Eq.trans ?_ hh.2.2⟩
    rw [← he,pos,pos,sum_range_succ]

#print axioms tracks
end
end KiwiLean.P5a.Crossing.Dual
