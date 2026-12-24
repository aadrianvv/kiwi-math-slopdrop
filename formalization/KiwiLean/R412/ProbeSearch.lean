import KiwiLean.R412.ProbePaths
import KiwiLean.R412.SearchEncoding

/-!
# R412: certifying the realized path tests

The probes at each round may be chosen by an arbitrary adaptive
procedure carrying its random state. We compute their full separation
oracle including the particular paths used in each returned row.
Given a geometric real witness for the true guess, a rational feasible
point, and linear minimization on its bounded rational base polytope,
the search returns within budget and passes every realized probe,
including comparisons against *all* paths and choices. The LP routine
and the construction of the probes themselves remain parameters.
-/

set_option autoImplicit false

namespace KiwiLean.R412.Adaptive

variable {V X ι S : Type*} [PseudoMetricSpace X] {m N : ℕ}

theorem bundle_min (y : Point m) (p r : ℕ → List (Fin m)) (l : List ℕ)
    (h : ∀ i ∈ l, cost y (p i) ≤ cost y (r i)) :
    cost y (l.map p).flatten ≤ cost y (l.map r).flatten := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    simp only [List.map_cons,List.flatten_cons,cost,List.map_append,List.sum_append]
    exact add_le_add (h i (by simp)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

namespace Coordinates

variable (d : Coordinates V m) [DecidableEq V] [Fintype V] (vertices : List V)

def passes (q : Probe V N) (y : Point m) :=
  ∀ r : ℕ → List (Fin m),
    (∀ h ≤ q.level.val, LabelWalk (d.links q h) Finset.univ q.start (q.centres h) (r h)) →
      y (d.targetIndex q) ≤ cost y (bundle r q.level).flatten + 1/8

def failedProbe (y : Point m) (q : Probe V N) : Bool :=
  decide (cost y (d.selected vertices q y).flatten + 1/8 < y (d.targetIndex q))

def scan (probes : S → Point m → List (Probe V N)) (next : S → Point m → Probe V N → S)
    (s : S) (y : Point m) : Option (Point m × S) :=
  ((probes s y).find? (d.failedProbe vertices y)).map fun q =>
    (row (d.targetIndex q) (d.selected vertices q y).flatten, next s y q)

variable {d vertices} {probes : S → Point m → List (Probe V N)}
  {next : S → Point m → Probe V N → S} {y : Point m}

theorem pass_iff (hv : ∀ a, a ∈ vertices) (hp : d.Positive N y) (q : Probe V N) :
    d.passes q y ↔ ¬d.failedProbe vertices y q = true := by
  simp only [failedProbe,decide_eq_true_eq,not_lt]
  constructor
  · intro h
    exact h (d.paths vertices q y) (fun _ hh => (paths_spec hv hp hh).1)
  · intro he r hr
    apply he.trans
    apply add_le_add_left
    exact bundle_min _ _ _ _ fun k hk =>
      let hh : k ≤ q.level := Nat.le_of_lt_succ (List.mem_range.mp hk)
      (paths_spec hv hp hh).2.2 _ (hr k hh)

theorem scan_iff (hv : ∀ a, a ∈ vertices) (hp : d.Positive N y) (s : S) :
    d.scan vertices probes next s y = none ↔ ∀ q ∈ probes s y, d.passes q y := by
  simp only [scan,Option.map_eq_none_iff,List.find?_eq_none,pass_iff hv hp]

variable {P : Point m → Prop} {lp : Point m → Point m}
  {w : Fin m → ℝ} {scales : ℕ → ℝ} {f : V → X}

theorem Witness.path_tests (hw : d.Witness w scales f N) (hv : ∀ a, a ∈ vertices)
    (hp : ∀ z, P z → d.Positive N z) (probes : S → Point m → List (Probe V N))
    (next : S → Point m → Probe V N → S) :
    PathTests P (d.scan vertices probes next) N (Fintype.card V) w := by
  intro s y a t hy h
  obtain ⟨q,hq,he⟩ := Option.map_eq_some_iff.mp h
  have hc := List.find?_some hq
  have hh := hp y hy
  obtain ⟨hl,hn⟩ := selected_lengths hv hh q
  exact ⟨d.targetIndex q,d.selected vertices q y,(Prod.mk.inj he).1.symm,hl,hn,
    of_decide_eq_true hc,hw.selected_valid hv hh q⟩

theorem probe_search [Finite ι] (a : ι → Point m) (r : ι → ℚ)
    (base : ∀ z, (∀ i, dot (a i) z ≤ r i) → P z)
    (hbase : ∀ i, evaluate (a i) w ≤ r i)
    (hw : d.Witness w scales f N) (hv : ∀ a, a ∈ vertices)
    (hp : ∀ z, P z → d.Positive N z) (H : LinearOracle P lp) (hm : 0 < m)
    (probes : S → Point m → List (Probe V N)) (next : S → Point m → Probe V N → S)
    (s : S) (hy : P y) :
    let A := cutBound N (Fintype.card V)
    ∃ t z, search lp (d.scan vertices probes next) A (outer m A) s y = some (t,z) ∧
      P z ∧ ∀ q ∈ probes t z, d.passes q z := by
  obtain ⟨t,z,hs,hz,he⟩ := path_search a r base w hbase H hm
    (hw.path_tests hv hp probes next) s hy
  exact ⟨t,z,hs,hz,(scan_iff hv (hp _ hz) t).mp he⟩

/-- Starting at a zero-objective LP solution gives a concrete
denominator bound independent of the real witness. -/
theorem probe_search_encoded [Finite ι] (a : ι → Point m) (r : ι → ℚ)
    (base : ∀ z, (∀ i, dot (a i) z ≤ r i) → P z)
    (hbase : ∀ i, evaluate (a i) w ≤ r i)
    (hw : d.Witness w scales f N) (hv : ∀ a, a ∈ vertices)
    (hp : ∀ z, P z → d.Positive N z) (H : LinearOracle P lp) (hm : 0 < m)
    {L : ℕ} (hL : 0 < L) (hlp : ∀ c, Encoded (lp c) L)
    (probes : S → Point m → List (Probe V N)) (next : S → Point m → Probe V N → S)
    (s : S) :
    let A := cutBound N (Fintype.card V)
    ∃ t z, search lp (d.scan vertices probes next) A (outer m A) s (lp (fun _ => 0)) =
      some (t,z) ∧ P z ∧ Encoded z (L*(L*denominator m A)^(outer m A * inner m A)) ∧
        ∀ q ∈ probes t z, d.passes q z := by
  obtain ⟨t,z,hs,hz,he⟩ := probe_search a r base hbase hw hv hp H hm probes next s
    (H.feasible (fun _ => 0))
  exact ⟨t,z,hs,hz,search_encoding hm (by unfold cutBound; omega) hL hlp (hlp _) hs,he⟩

end Coordinates

end KiwiLean.R412.Adaptive
