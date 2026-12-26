import KiwiLean.S0047.FiniteOracle26NativeChars

/-! A partially memoized Murnaghan–Nakayama evaluator. On a table miss,
the evaluator consults the tables again on the *children*. A previously
certified base table and a small set of extra local equations therefore
suffice; one does not have to memoize every ancestor of a saved state. -/
namespace KiwiLean.S0047.FiniteAtlas26.NativeChars.RecursiveMemo

def read (base extra : MNCache) (u c : List ℕ) : ℤ :=
  match base u c with
  | some z => z
  | none => match extra u c with
    | some z => z
    | none =>
      if c.sum ≤ 10 then tenChar u c else
      if c = List.replicate c.sum 1 then listDimension u else
      match c with
      | [] => if u = [] then 1 else 0
      | k :: s => listRim (fun v => read base extra v s) u k
termination_by structural c

private theorem read_miss (base extra : MNCache) (u c : List ℕ)
    (hb : base u c = none) (he : extra u c = none) :
    read base extra u c = EndpointOracle.step (read base extra) u c := by
  cases c <;> rw [read.eq_def, hb, he] <;> rfl

/-- All shapes, all cycle lists, no validity or completeness assumption on the
tables. Base hits are known character values. Extra hits need only the local
recurrence in the newly memoized evaluator. -/
theorem correct (base extra : MNCache)
    (genuine : ∀ u c z, base u c = some z → directEndpoint u c = z)
    (local_eq : ∀ u c z, extra u c = some z →
        EndpointOracle.step (read base extra) u c = z) :
    read base extra = directEndpoint := by
  have one (u c : List ℕ)
      (hs : EndpointOracle.step (read base extra) u c = directEndpoint u c) :
      read base extra u c = directEndpoint u c := by
    cases hb : base u c with
    | some z =>
      rw [read.eq_def, hb]
      exact (genuine u c z hb).symm
    | none =>
      cases he : extra u c with
      | some z =>
        rw [read.eq_def, hb, he]
        exact (local_eq u c z he).symm.trans hs
      | none => exact (read_miss base extra u c hb he).trans hs
  funext u c
  induction c generalizing u with
  | nil =>
    apply one
    exact (show EndpointOracle.step (read base extra) u [] =
      EndpointOracle.step directEndpoint u [] from rfl).trans (EndpointOracle.step_direct u [])
  | cons k c ih =>
    apply one
    calc
      _ = EndpointOracle.step directEndpoint u (k :: c) := by
        simp only [EndpointOracle.step, ih]
      _ = _ := EndpointOracle.step_direct _ _

#print axioms correct
end KiwiLean.S0047.FiniteAtlas26.NativeChars.RecursiveMemo
