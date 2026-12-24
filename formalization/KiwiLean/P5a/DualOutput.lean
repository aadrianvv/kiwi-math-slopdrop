import KiwiLean.P5a.DualRegister
import KiwiLean.P5a.DualTime

/-! The infinite path of actual observation increments, with a
measurable evaluation map and exact agreement on every settled slot. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter
noncomputable section

def output (R : ℝ) (N : ℕ) (ω : Tape) (j : ℕ) : ℝ :=
  limsup (fun i ↦ (logbook R N i ω).2.2.2 j) atTop

theorem output_meas (R : ℝ) (N : ℕ) : Measurable (output R N) := by
  refine Measurable.of_eval fun j ↦ ?_
  exact Measurable.limsup (f := fun i ω ↦ (logbook R N i ω).2.2.2 j)
    (fun i ↦ (measurable_pi_apply j).comp (logbook_meas R N i).snd.snd.snd)

variable {R : ℝ} {N i j : ℕ} {ω : Tape}

theorem record_growth (c : Proposal) (k : ℕ) (d : ℕ → ℝ) (r : Proposal) :
    k ≤ (record c k d r).2.2.1 ∧
    ∀ j < k, (record c k d r).2.2.2 j = d j := by
  unfold record
  split
  · exact ⟨le_rfl,fun _ _ ↦ rfl⟩
  · exact ⟨Nat.le_succ _,fun j hj ↦ Function.update_of_ne hj.ne _ _⟩

theorem output_eq (hj : j < (logbook R N i ω).2.2.1) :
    output R N ω j = (logbook R N i ω).2.2.2 j := by
  have he (n : ℕ) (h : i ≤ n) : j < (logbook R N n ω).2.2.1 ∧
      (logbook R N n ω).2.2.2 j = (logbook R N i ω).2.2.2 j := by
    induction n, h using Nat.le_induction with
    | base => exact ⟨hj,rfl⟩
    | succ n _ ih =>
      let x := logbook R N n ω
      let p := proposal n ω
      let a := usePair x p
      let r := move a (roll a (clip R (path R N n ω) a) (toss n ω))
      have hh := record_growth (origin x p) x.2.2.1 x.2.2.2 r
      exact ⟨ih.1.trans_le hh.1,(hh.2 j ih.1).trans ih.2⟩
  unfold output
  have h : (fun n ↦ (logbook R N n ω).2.2.2 j) =ᶠ[atTop]
      fun _ ↦ (logbook R N i ω).2.2.2 j :=
    (eventually_ge_atTop i).mono fun n hn ↦ (he n hn).2
  rw [limsup_congr h,limsup_const]

theorem final_growth (h : ¬ active (path R N i ω)) :
    (logbook R N (i+1) ω).2.2.1 = (logbook R N i ω).2.2.1 + 1 := by
  let x := logbook R N i ω
  let a := usePair x (proposal i ω)
  have he : ¬ live (move a (roll a a (toss i ω))) := by
    unfold roll jump
    split <;> simp [move,live]
  change (record (origin x (proposal i ω)) x.2.2.1 x.2.2.2
    (move a (roll a (clip R (path R N i ω) a) (toss i ω)))).2.2.1 = _
  rw [clip,ite_eq_right h,record,ite_eq_right he]

theorem settled (h : ¬ active (path R N i ω)) (k : ℕ) :
    ∀ᶠ n in atTop, k ≤ (logbook R N n ω).2.2.1 := by
  have he (n : ℕ) (hn : i ≤ n) : n ≤ i + (logbook R N n ω).2.2.1 := by
    induction n, hn using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      rw [final_growth (R := R) (N := N) (ω := ω) (i := n) (by rwa [frozen h hn])]
      omega
  filter_upwards [eventually_ge_atTop (i+k)] with n hn
  have := he n (by omega)
  omega

#print axioms output_meas
#print axioms output_eq
#print axioms settled
end
end KiwiLean.P5a.Crossing.Dual
