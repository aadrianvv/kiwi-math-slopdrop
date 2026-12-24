import KiwiLean.R398.PeelTree

/-!
# Local deterministic block data

The two quadrilaterals begin on the same physical set.
All inequalities are pathwise; there are no history labels,
integrability, freshness or conditional probabilities to supply.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

structure Kinetic (z y : State) (w ε K A : ℝ) : Prop where
  jump : Jump (mesh ε) K z y
  tip : |w| ≤ 2*mesh ε
  stop : mesh ε ^ 2 ≤ w ^ 2 + dt z y
  left : z.angle ≤ 2*K*mesh ε → w ≤ dx z y
  shift : 2*K*mesh ε ≤ z.angle →
    |centered z y - w| * distEnd z.angle ^ 2 ≤ A * mesh ε * dt z y

structure Tested {Q : Quad} (S : Scan Q) (p : Triple) (u A : ℝ)
    (w t : Config → ℝ) : Prop where
  close : ‖Q.offsets-p‖ ≤ A*u^3
  start : |Q.prob-Phi Q.offsets| ≤ A*u^3
  move : ∀ ω, Move Q.offsets (S.final ω).offsets (w ω) (t ω) u A
  last : ∀ ω, |(S.final ω).prob - Phi (S.final ω).offsets| ≤ A*u^3

theorem Tested.scanned {Q : Quad} {S : Scan Q} {p : Triple} {u A : ℝ}
    {w t : Config → ℝ} (h : Tested S p u A w t)
    {B : Block} (fresh : Fresh B.cell Q.sites)
    (eq : ∀ ω ∈ B.cell, t ω = dt B.start (B.next ω)) :
    Scanned B p u A w := by
  refine ⟨Q,S,fresh,h.close,h.start,?_⟩
  intro ω mem
  rw [← eq ω mem]
  exact ⟨h.move ω,h.last ω⟩

structure Round {ι : Type} (X : ι → Frame) (i : ι) (ε K A : ℝ) where
  Q : Quad
  R : Quad
  sameQ : Q.sites = (X i).sites
  sameR : R.sites = (X i).sites
  tree : Tree X (X i).sites (X i).white Q R
  step : tree.queries
  gap : ε ≤ 2*π-(X i).state.angle
  kinetic : ∀ ω, Kinetic (X i).state (X (tree.result ω).1).state (tree.result ω).2 ε K A
  reg : Tested tree.first Cardy.regular (mesh ε) A (fun ω => (tree.result ω).2)
    (fun ω => dt (X i).state (X (tree.result ω).1).state)
  sk : Tested tree.second skew (mesh ε) A (fun ω => (tree.result ω).2)
    (fun ω => dt (X i).state (X (tree.result ω).1).state)

namespace Round

variable {ι : Type} {X : ι → Frame} {i : ι} {ε K A : ℝ} (r : Round X i ε K A)

def dest (ω : Config) := (r.tree.result ω).1

def tip (ω : Config) := (r.tree.result ω).2

theorem revealed {B : Block} (fresh : Fresh B.cell (X i).sites)
    (start : B.start = (X i).state)
    (last : ∀ ω ∈ B.cell, B.next ω = (X (r.dest ω)).state) :
    Revealed B ε K A := by
  have fin : (X i).sites.Finite := r.sameQ ▸ r.Q.domain.1
  have eq (ω : Config) (mem : ω ∈ B.cell) :
      dt (X i).state (X (r.dest ω)).state = dt B.start (B.next ω) := by
    rw [last ω mem,start]
  have kin (ω : Config) (mem : ω ∈ B.cell) : Kinetic B.start (B.next ω) (r.tip ω) ε K A := by
    rw [start,last ω mem]
    exact r.kinetic ω
  refine ⟨r.tip,?_,r.reg.scanned (r.sameQ.symm ▸ fresh) eq,
    r.sk.scanned (r.sameR.symm ▸ fresh) eq⟩
  refine ⟨start.symm ▸ r.gap,fun ω mem => (kin ω mem).jump,?_,?_,
    fun ω mem => (kin ω mem).tip,fun ω mem => (kin ω mem).stop,
    fun near ω mem => (kin ω mem).left near,fun far ω mem => (kin ω mem).shift far⟩
  · exact (r.tree.integrable fin id).integrableOn
  · exact (r.tree.integrable fin fun w => w^2).integrableOn

end Round

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
