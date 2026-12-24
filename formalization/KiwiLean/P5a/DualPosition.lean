import KiwiLean.P5a.DualOutput
import KiwiLean.P5a.Lis

/-! No change of sample path: the two-clock position is the walk of
the recorded increments plus the unfinished part of the current
observation. This holds pathwise up to the last skeleton event. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

open Classical in
def displacement (R : ℝ) (s : State) (p : Proposal) (t : ℝ) :=
  if active s then roll (obs s p) (sk R s) t else 0

def pos (R : ℝ) (N i : ℕ) (ω : Tape) :=
  ∑ j ∈ range i, displacement R (path R N j ω) (proposal j ω) (toss j ω)

open Classical in
def gap (x : Reg) := if live x.1 then x.1.1 - x.2.1.1 else 0

def consistent (x : Reg) := x.1.1+x.1.2 = x.2.1.1 + x.2.1.2

theorem record_sum (c : Proposal) (k : ℕ) (d : ℕ → ℝ) (a : Proposal) (y : ℝ)
    (h : a.1+a.2 = c.1+c.2) : consistent (record c k d (move a y)) := by
  unfold record
  split <;> simp [consistent,move,h]

theorem record_pay (z : ℕ → ℝ) (c : Proposal) (k : ℕ) (d : ℕ → ℝ) (a : Proposal) (y : ℝ)
    (h : a.1+a.2 = c.1+c.2) (hr : feasible (move a y))
    (hz : ∀ j < (record c k d (move a y)).2.2.1, z j = (record c k d (move a y)).2.2.2 j) :
    walk z (record c k d (move a y)).2.2.1 + gap (record c k d (move a y)) =
      walk z k + (a.1 - c.1) + y := by
  by_cases hl : live (move a y)
  · rw [record,ite_eq_left hl]
    simp only [gap,ite_eq_left hl]
    change walk z k + (a.1 + y - c.1) = _
    ring
  rw [record,ite_eq_right hl] at hz ⊢
  have he : z k = payment c (move a y) := (hz k (Nat.lt_succ_self _)).trans
    (Function.update_self _ _ _)
  have he' : payment c (move a y) = (a.1 - c.1) + y := by
    unfold payment
    split
    next h₀ =>
      change a.1 + y = 0 at h₀
      linarith
    next h₀ =>
      have hh := hr.2.eq_or_lt.resolve_right
        (fun hu ↦ hl ⟨lt_of_le_of_ne hr.1 (Ne.symm h₀),hu⟩)
      change 0 = a.2-y at hh
      linarith
  simp only [gap,ite_eq_right hl,add_zero,walk,sum_range_succ,he,he',add_assoc]

theorem sample_pay {R : ℝ} (hr : 0 < R) (z : ℕ → ℝ) (s : State) (x : Reg)
    (p : Proposal) (t : ℝ) (hp : live p) (hx : consistent x)
    (hs : active s) (hsync : x.1 = s.1)
    (hz : ∀ j < (sampleStep R (s,x,p,t)).2.2.1,
      z j = (sampleStep R (s,x,p,t)).2.2.2 j) :
    consistent (sampleStep R (s,x,p,t)) ∧
    walk z (sampleStep R (s,x,p,t)).2.2.1 + gap (sampleStep R (s,x,p,t)) =
      walk z x.2.2.1 + gap x + displacement R s p t := by
  let a := usePair x p
  let c := origin x p
  have he : a.1 + a.2 = c.1 + c.2 := by
    by_cases h : live x.1
    · simpa only [a,c,usePair,origin,ite_eq_left h,consistent] using hx
    · simp [a,c,usePair,origin,h]
  have hg : gap x = a.1-c.1 := by by_cases h : live x.1 <;> simp [gap,a,c,usePair,origin,h]
  have ha : a = obs s p := by
    classical
    exact congrArg (fun q : Proposal ↦ if live q then q else p) hsync
  let y := roll a (clip R s a) t
  have hd : displacement R s p t = y := by simp [displacement,hs,y,clip,ha]
  have hv : feasible (move a y) := by
    unfold y
    rw [clip,ite_eq_left hs,ha]
    exact (valid_after (obs_live s hp) (sk_live s hr) 0 t).1
  rw [hg,hd]
  exact ⟨record_sum c x.2.2.1 x.2.2.2 a y he,record_pay z c x.2.2.1 x.2.2.2 a y he hv hz⟩

theorem same_path {R : ℝ} (hr : 0 < R) (N : ℕ) {ω : Tape}
    (hp : ∀ j, live (proposal j ω)) (i : ℕ) (hi : i ≤ time R N ω) :
    consistent (logbook R N i ω) ∧
    walk (output R N ω) (logbook R N i ω).2.2.1 + gap (logbook R N i ω) = pos R N i ω := by
  induction i with
  | zero => simp [consistent,logbook,carry,emptyReg,walk,gap,live,pos]
  | succ i ih =>
    have hs : active (path R N i ω) := by
      by_contra hn
      have hh := (stopping (R := R) (N := N) (ω := ω) ⟨i,hn⟩).2 i
      exact hn (hh.mpr hi)
    obtain ⟨hx,he⟩ := ih (Nat.le_of_succ_le hi)
    have hh := sample_pay hr (output R N ω) (path R N i ω) (logbook R N i ω)
      (proposal i ω) (toss i ω) (hp i) hx hs (logbook_sync R N i ω hs)
      (fun _ hj ↦ output_eq (R := R) (N := N) (ω := ω) (i := i+1) hj)
    refine ⟨hh.1,hh.2.trans ?_⟩
    rw [he,pos,pos,sum_range_succ]

#print axioms same_path
end
end KiwiLean.P5a.Crossing.Dual

