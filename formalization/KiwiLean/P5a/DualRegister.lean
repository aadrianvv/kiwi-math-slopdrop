import KiwiLean.P5a.DualProbe

/-! Recording actual observation increments. When the skeleton ends
we no longer clip at its edges, so a pending observation settles in
one toss, and each later event also settles a fresh observation. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter
noncomputable section

/-- Pending distances, launch pair (original distances), number
settled, sequence of settled displacements. -/
abbrev Reg := Proposal × Proposal × ℕ × (ℕ → ℝ)

def emptyReg : Reg := ((0,0),(0,0),0,fun _ ↦ 0)

def payment (c r : Proposal) : ℝ := if r.1 = 0 then -c.1 else c.2

open Classical in
def record (c : Proposal) (k : ℕ) (d : ℕ → ℝ) (r : Proposal) : Reg :=
  if live r then (r,c,k,d) else (r,c,k+1,Function.update d k (payment c r))

open Classical in
def usePair (x : Reg) (p : Proposal) := if live x.1 then x.1 else p

open Classical in
def origin (x : Reg) (p : Proposal) := if live x.1 then x.2.1 else p

open Classical in
def clip (R : ℝ) (s : State) (a : Proposal) := if active s then sk R s else a

def sampleStep (R : ℝ) : Update Reg := fun z ↦
  let s := z.1
  let x := z.2.1
  let p := z.2.2.1
  let a := usePair x p
  let r := move a (roll a (clip R s a) z.2.2.2)
  record (origin x p) x.2.2.1 x.2.2.2 r

def logbook (R : ℝ) (N : ℕ) := carry R N (sampleStep R) emptyReg

variable {Ξ : Type*} [MeasurableSpace Ξ]

theorem measurable_record {c r : Ξ → Proposal} {k : Ξ → ℕ} {d : Ξ → ℕ → ℝ}
    (hc : Measurable c) (hk : Measurable k) (hd : Measurable d) (hr : Measurable r) :
    Measurable (fun ω ↦ record (c ω) (k ω) (d ω) (r ω)) := by
  have hp : Measurable (fun ω ↦ payment (c ω) (r ω)) :=
    Measurable.ite (measurableSet_eq_fun hr.fst measurable_const) hc.fst.neg hc.snd
  have hu : Measurable (fun ω ↦ Function.update (d ω) (k ω) (payment (c ω) (r ω))) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const hk) hp
      ((measurable_pi_apply i).comp hd)
  exact Measurable.ite (measurable_live hr) (hr.prodMk (hc.prodMk (hk.prodMk hd)))
    (hr.prodMk (hc.prodMk ((hk.add measurable_const).prodMk hu)))

theorem measurable_sampleStep (R : ℝ) : Measurable (sampleStep R) := by
  have h : Measurable (id : State × Reg × Proposal × ℝ → State × Reg × Proposal × ℝ) :=
    measurable_id
  have hs := h.fst
  have hx := h.snd.fst
  have hp := h.snd.snd.fst
  have ht := h.snd.snd.snd
  have ha : Measurable (fun z : State × Reg × Proposal × ℝ ↦ usePair z.2.1 z.2.2.1) :=
    Measurable.ite (measurable_live hx.fst) hx.fst hp
  have hc : Measurable (fun z : State × Reg × Proposal × ℝ ↦ origin z.2.1 z.2.2.1) :=
    Measurable.ite (measurable_live hx.fst) hx.snd.fst hp
  have hb : Measurable (fun z : State × Reg × Proposal × ℝ ↦
      clip R z.1 (usePair z.2.1 z.2.2.1)) :=
    Measurable.ite (measurable_active hs)
      (Measurable.ite (measurable_live hs.snd.fst) hs.snd.fst measurable_const) ha
  have hy := jump_measurable (ha.fst.min hb.fst) (ha.snd.min hb.snd) ht
  exact measurable_record hc hx.snd.snd.fst hx.snd.snd.snd
    ((ha.fst.add hy).prodMk (ha.snd.sub hy))

theorem logbook_meas (R : ℝ) (N i : ℕ) : Measurable (logbook R N i) :=
  carry_meas R N emptyReg i (measurable_sampleStep R)

theorem logbook_sync (R : ℝ) (N i : ℕ) (ω : Tape) (h : active (path R N i ω)) :
    (logbook R N i ω).1 = (path R N i ω).1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hh : active (path R N i ω) := by
      by_contra hn
      rw [path,evolve,ite_eq_right hn] at h
      contradiction
    have he : usePair (logbook R N i ω) (proposal i ω) = obs (path R N i ω) (proposal i ω) := by
      rw [usePair,ih hh,obs]
    have hf (c : Proposal) (k : ℕ) (d : ℕ → ℝ) (r : Proposal) : (record c k d r).1 = r := by
      unfold record; split <;> rfl
    change (sampleStep R (path R N i ω,logbook R N i ω,ω i)).1 = _
    rw [path,evolve,ite_eq_left hh]
    simp only [sampleStep,hf,clip,ite_eq_left hh]
    unfold proposal at he
    exact congrArg (fun a ↦ move a (roll a (sk R (path R N i ω)) (toss i ω))) he

#print axioms logbook_meas
#print axioms logbook_sync
end
end KiwiLean.P5a.Crossing.Dual
