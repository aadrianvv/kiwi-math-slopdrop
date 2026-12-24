import KiwiLean.R412.ConeCut
import KiwiLean.R412.ConeAttach

/-!
# R412: the recursive low-stretch program

The solver for depth h is passed to the outer-region loop, which
invokes it once per nonempty child. The cardinality fuel bounds the
number of cone removals. Each excess distance uses the original
Boolean graph restricted to the current outer set.
-/

set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Stretch.Cone.Run

abbrev Solver (X : Type*) := Finset X → X → ℕ → (X → ℕ) → Result X

variable {X J : Type*} [DecidableEq X] (g : Adj X) (v : List X)

def tip (U : Finset X) (o : X) (r : X → ℕ) (t : ℕ) (A : Finset X) :=
  first (fun z => decide (z ∈ U ∧ r z = t+1 ∧ ∃ y ∈ A, g z y = true)) o v

def link (A : Finset X) (z : X) :=
  first (fun y => decide (y ∈ A ∧ g z y = true)) z v

variable [Fintype X] [Fintype J] (src dst : J → X) (k : ℕ)

def sweep (sub : Solver X) (A : Finset X) (o : X) (r : X → ℕ) (R t d : ℕ) :
    ℕ → Finset X → Result X
  | 0, _ => sub A o t r
  | n+1, U =>
    if U.Nonempty then
      let z := tip g v U o r t A
      let y := link g v A z
      let W := cone g U z r
      let i := sparse src dst U k d W
      let B := W i
      let tail := sweep sub A o r R t d n (U \ B)
      let child := sub B z (R+2*i-r z) (rank (restrict g U) z)
      .join tail child y z
    else sub A o t r

def plan : ℕ → Solver X
  | 0 => fun S o _ r => bfs g v o r S.card S
  | h+1 => fun S o R r =>
    if R < block k then bfs g v o r S.card S else
      let d := R/block k
      let i := sparse src dst S k d fun i => central S r (R/2+2*i)
      let t := R/2+2*i
      let A := central S r t
      let U := S \ A
      .mark (sweep g v src dst k (plan h) A o r R t d U.card U)

variable {g v}
variable {G : SimpleGraph X} {o z : X} {S U : Finset X} {R t : ℕ}

omit [Fintype X] [Fintype J] in
lemma bridge_spec (H : Represents g G) (hv : ∀ i, i ∈ v)
    {L : Layer G S o R} (hq : L.Remainder t U) (hu : U.Nonempty) :
    let z := tip g v U o L.rank t (L.core t)
    let y := link g v (L.core t) z
    z ∈ U ∧ L.rank z = t+1 ∧ y ∈ L.core t ∧ G.Adj z y := by
  intro z y
  have hh : z ∈ U ∧ L.rank z = t+1 ∧ ∃ w ∈ L.core t, g z w = true := by
    obtain ⟨a,ha,he,w,hw,hadj⟩ := hq.bridge hu
    exact first_decide (p := fun u => u ∈ U ∧ L.rank u = t+1 ∧
      ∃ w ∈ L.core t, g u w = true) hv o ⟨a,ha,he,w,hw,(H a w).mpr hadj⟩
  have hy : y ∈ L.core t ∧ g z y = true :=
    first_decide (p := fun w => w ∈ L.core t ∧ g z w = true) hv z hh.2.2
  exact ⟨hh.1,hh.2.1,hy.1,(H z y).mp hy.2⟩

#print axioms bridge_spec
end KiwiLean.R412.Stretch.Cone.Run
