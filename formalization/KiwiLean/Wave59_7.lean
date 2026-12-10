import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Pi

/-! MO 479713. Deterministic pair-distance queries, with a diametral pair as
output. The minimax characterization and the deletion of uninformative queries
are proved here. The two finite game evaluations use the external exact replays
in the Wave 59.7 result directory. -/
namespace KiwiLean.Wave59_7

variable {Q W : Type*} [Fintype Q]

/-- Adaptive strategies may stop before consuming their budget. -/
inductive Strategy (Q : Type*) : ℕ → Type _
  | output {k} (pair : Q) : Strategy Q k
  | query {k} (pair : Q) (after : ℕ → Strategy Q k) : Strategy Q (k+1)

def Strategy.run (answer : W → Q → ℕ) (w : W) : Strategy Q k → Q
  | .output p => p
  | .query p after => (after (answer w p)).run answer w

variable (answer : W → Q → ℕ)

def Good (w : W) (p : Q) := ∀ q, answer w q ≤ answer w p
def Solvable (k : ℕ) (S : Finset W) :=
  ∃ s : Strategy Q k, ∀ w ∈ S, Good answer w (s.run answer w)

private def leaf (S : Finset W) := ∃ q, ∀ w ∈ S, Good answer w q
private def splits (S : Finset W) (q : Q) :=
  ∃ u ∈ S, ∃ v ∈ S, answer u q ≠ answer v q
private def branch (S : Finset W) (q : Q) (a : ℕ) := S.filter fun w => answer w q = a

private instance (S : Finset W) : Decidable (leaf answer S) := by unfold leaf Good; infer_instance
private instance (S : Finset W) (q : Q) : Decidable (splits answer S q) := by unfold splits; infer_instance

/-- Exact search over informative first queries and all realized answers. -/
def wins : ℕ → Finset W → Bool
  | 0, S => decide (leaf answer S)
  | k+1, S => decide (leaf answer S ∨ ∃ q, splits answer S q ∧
      ∀ w ∈ S, wins k (branch answer S q (answer w q)) = true)

private theorem wins_mono {k : ℕ} {S : Finset W} (h : wins answer k S = true) :
    wins answer (k+1) S = true := by
  induction k generalizing S with
  | zero => exact decide_eq_true (Or.inl (of_decide_eq_true h))
  | succ k ih =>
    rcases of_decide_eq_true h with t | ⟨q,hs,ha⟩
    · exact decide_eq_true (Or.inl t)
    · exact decide_eq_true (Or.inr ⟨q,hs,fun w hw => ih (ha w hw)⟩)

/-- Covers every deterministic adaptive strategy, including repeated queries and
early stopping. A non-splitting query has one possible answer and can be skipped. -/
theorem wins_iff [Nonempty Q] (k : ℕ) (S : Finset W) :
    wins answer k S = true ↔ Solvable answer k S := by
  classical
  let defaultPair : Q := Classical.arbitrary Q
  induction k generalizing S with
  | zero =>
    constructor
    · intro h
      obtain ⟨q,hq⟩ := of_decide_eq_true h
      exact ⟨.output q,hq⟩
    · rintro ⟨s,hs⟩
      cases s with | output q => exact decide_eq_true ⟨q,hs⟩
  | succ k ih =>
    constructor
    · intro h
      rcases of_decide_eq_true h with ⟨q,hq⟩ | ⟨q,_,all⟩
      · exact ⟨.output q,hq⟩
      · have child (a : ℕ) : Solvable answer k (branch answer S q a) := by
          by_cases hit : ∃ w ∈ S, answer w q = a
          · obtain ⟨w,hw,rfl⟩ := hit
            exact (ih _).mp (all w hw)
          · exact ⟨.output defaultPair, fun w hw =>
              (hit ⟨w,(Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2⟩).elim⟩
        choose after ha using child
        exact ⟨.query q after, fun w hw => ha _ w (Finset.mem_filter.mpr ⟨hw,rfl⟩)⟩
    · rintro ⟨s,hs⟩
      cases s with
      | output q => exact decide_eq_true (Or.inl ⟨q,hs⟩)
      | query q after =>
        by_cases sp : splits answer S q
        · apply decide_eq_true
          refine Or.inr ⟨q,sp,fun w _ => (ih _).mpr ⟨after (answer w q),?_⟩⟩
          intro v hv
          obtain ⟨vs,eq⟩ := Finset.mem_filter.mp hv
          simpa only [Strategy.run,eq] using hs v vs
        · rcases S.eq_empty_or_nonempty with rfl | ⟨w,hw⟩
          · exact decide_eq_true (Or.inl ⟨defaultPair,by simp⟩)
          · apply wins_mono answer
            apply (ih _).mpr
            refine ⟨after (answer w q),fun v hv => ?_⟩
            have eq : answer v q = answer w q := by
              by_contra ne
              exact sp ⟨v,hv,w,hw,ne⟩
            simpa only [Strategy.run,eq] using hs v hv

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Profile (n : ℕ) := Pair n → ℕ

noncomputable def treeProfiles (n : ℕ) : Finset (Profile n) := by
  classical
  exact (Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.IsTree)).image
    (fun G p => G.dist p.val.1 p.val.2)

def readDistance {n} (w : Profile n) (p : Pair n) := w p

/-- The finite premises are the yes/no minimax search results for the complete
set of labelled tree distance profiles. Individual profiles can coincide without
affecting any transcript or possible output. -/
def Evaluations (n budget : ℕ) :=
  wins (@readDistance n) budget (treeProfiles n) = true ∧
  wins (@readDistance n) (budget-1) (treeProfiles n) = false

/-- Correctness means that the returned pair is at maximum graph distance in
every hidden tree, even if the strategy never queried that pair. -/
def TreeSolvable (n k : ℕ) :=
  ∃ s : Strategy (Pair n) k, ∀ G : SimpleGraph (Fin n), G.IsTree →
    let profile : Profile n := fun p => G.dist p.val.1 p.val.2
    let result := s.run readDistance profile
    ∀ q : Pair n, G.dist q.val.1 q.val.2 ≤ G.dist result.val.1 result.val.2

private theorem profile_iff (n k : ℕ) :
    Solvable (@readDistance n) k (treeProfiles n) ↔ TreeSolvable n k := by
  classical
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s,fun G hG => ?_⟩
    exact hs (fun p => G.dist p.val.1 p.val.2)
      (Finset.mem_image.mpr ⟨G,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hG⟩,rfl⟩)
  · rintro ⟨s,hs⟩
    refine ⟨s,fun w hw => ?_⟩
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hw
    exact hs G (Finset.mem_filter.mp hG).2

def ExactCost (n budget : ℕ) := ∀ k, TreeSolvable n k ↔ budget ≤ k

theorem exact_of_evaluations {n budget : ℕ} [Nonempty (Pair n)]
    (ev : Evaluations n budget) : ExactCost n budget := by
  intro k
  rw [← profile_iff, ← wins_iff]
  have up {a b} (hab : a ≤ b) (w : wins (@readDistance n) a (treeProfiles n) = true) :
      wins (@readDistance n) b (treeProfiles n) = true := by
    induction hab with
    | refl => exact w
    | step _ ih => exact wins_mono _ ih
  constructor
  · intro w
    by_contra! lt
    have := up (show k ≤ budget-1 by omega) w
    rw [ev.2] at this
    contradiction
  · intro le
    exact up le ev.1

/-- Wave 59.7, hybrid result. The six-vertex Python replay and seven-vertex C++
replay discharge the finite evaluations outside the Lean kernel. -/
theorem six_and_seven (six : Evaluations 6 7) (seven : Evaluations 7 9) :
    ExactCost 6 7 ∧ ExactCost 7 9 := by
  let _ : Nonempty (Pair 6) := ⟨⟨(0,1),by decide⟩⟩
  let _ : Nonempty (Pair 7) := ⟨⟨(0,1),by decide⟩⟩
  exact ⟨exact_of_evaluations six,exact_of_evaluations seven⟩

#print axioms wins_iff
#print axioms six_and_seven

end KiwiLean.Wave59_7
