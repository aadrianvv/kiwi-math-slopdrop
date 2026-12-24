import KiwiLean.R398.KSHexBoundaryValues
import KiwiLean.R398.KSDiskAngularCrossing
import KiwiLean.R398.KSHexRoutes
import KiwiLean.R398.CardyCoreEdges

/-! # Exact boundary side values from noninterlacing graph paths
The finite degree-one pairings already supply the two disjoint graph
paths. Only the preservation of disjointness and endpoints by the
physical disk-chart trace is used, not a boundary pairing assertion. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

def TraceSeparated {V : Set Site} (φ : Vertex V → ℂ) : Prop :=
  ∀ {σ : Edge V → ZMod 2} {a b c d : Vertex V}
    (p : ((graph V).selected σ).Walk a c) (q : ((graph V).selected σ).Walk b d),
    Disjoint {x | x∈p.support} {x | x∈q.support} →
    ∃ (P Q : ℝ → ℂ), Continuous P ∧ Continuous Q ∧
      (∀ t, ‖P t‖≤1) ∧ (∀ t, ‖Q t‖≤1) ∧ P 0=φ a ∧ P 1=φ c ∧
        Q 0=φ b ∧ Q 1=φ d ∧ ∀ t u, P t≠Q u

theorem TraceSeparated.not_crosses {V : Set Site} {φ : Vertex V → ℂ} (sep : TraceSeparated φ)
    {σ : Edge V → ZMod 2} {a b c d : Vertex V}
    (p : ((graph V).selected σ).Walk a c) (q : ((graph V).selected σ).Walk b d)
    (dis : Disjoint {x | x∈p.support} {x | x∈q.support})
    {α β γ δ : ℝ} (pa : φ a=direction α) (pb : φ b=direction β) (pc : φ c=direction γ) (pd : φ d=direction δ)
    (ab : α<β) (bc : β<γ) (cd : γ<δ) (da : δ<α+2*π) : False := by
  obtain ⟨P,Q,pC,qC,pIn,qIn,p0,p1,q0,q1,no⟩ := sep p q dis
  obtain ⟨s,t,eq⟩ := alternate_angles_paths_meet pC qC pIn qIn ab bc cd da
    (p0.trans pa) (p1.trans pc) (q0.trans pb) (q1.trans pd)
  exact no s t eq

theorem four_match_disjoint {V : Set Site} [Finite V] {u : Fin 3 → Vertex V} {x : Vertex V}
    (D : MarkGeometry (graph V) u x) (ξ : LoopFibre (graph V) (namedMarks u x))
    {i j k : Fin 3} (label : D.label ξ=k) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∃ (p : ((graph V).selected ξ.val).Walk x (u k))
      (q : ((graph V).selected ξ.val).Walk (u i) (u j)),
      Disjoint {x | x∈p.support} {x | x∈q.support} := by
  have P := D.label_reachable ξ
  rw [label] at P
  obtain ⟨p⟩ := P
  obtain ⟨q⟩ := other_anchors_pair D ξ ij (label.symm ▸ ik) (label.symm ▸ jk)
  refine ⟨p,q,Set.disjoint_left.mpr ?_⟩
  intro t hp hq
  have r : ((graph V).selected ξ.val).Reachable x (u i) :=
    (p.takeUntil t hp).reachable.trans (q.takeUntil t hq).reachable.symm
  exact ik ((D.label_eq_of_reach ξ r).trans label)

theorem side_forbidden_of_trace {V : Set Site} [Finite V] (A : Anchors V)
    {φ : Vertex V → ℂ} (sep : TraceSeparated φ) {m : Mid} (h : A.Good m)
    {z : Triple} (wide : SC.Wide z) {t : ℝ} {i : ℕ} (arc : SC.OpenArc z i t)
    (pos : ∀ j : Fin 3, φ (A.vertex j)=direction (![0,z 0,z 1] j))
    (pointPos : φ (middleVertex h.1)=direction t)
    (ξ : LoopFibre (graph V) (namedMarks A.vertex (middleVertex h.1))) :
    (A.geometry h).label ξ ≠ (⟨i%3,Nat.mod_lt _ (by decide)⟩ : Fin 3)+1 := by
  have a₀ : φ (A.vertex 0)=direction 0 := pos 0
  have a₁ : φ (A.vertex 1)=direction (z 0) := pos 1
  have a₂ : φ (A.vertex 2)=direction (z 1) := pos 2
  rcases arc with ⟨rfl,low,high⟩|⟨rfl,low,high⟩|⟨rfl,low,high⟩
  · intro l
    change (A.geometry h).label ξ=2 at l
    obtain ⟨p,q,dis⟩ := four_match_disjoint (A.geometry h) ξ (i:=0) (j:=1) l
      (by decide) (by decide) (by decide)
    exact sep.not_crosses q p dis.symm a₀ pointPos a₁ a₂ low high (by linarith [wide.next])
      (by linarith [wide.last,wide.endpt])
  · intro l
    change (A.geometry h).label ξ=0 at l
    obtain ⟨p,q,dis⟩ := four_match_disjoint (A.geometry h) ξ (i:=1) (j:=2) l
      (by decide) (by decide) (by decide)
    have dis' : Disjoint {x | x∈p.reverse.support} {x | x∈q.support} := by simpa using dis
    exact sep.not_crosses p.reverse q dis' a₀ a₁ pointPos a₂ (by linarith [wide.start]) low high
      (by linarith [wide.last,wide.endpt])
  · intro l
    change (A.geometry h).label ξ=1 at l
    obtain ⟨p,q,dis⟩ := four_match_disjoint (A.geometry h) ξ (i:=0) (j:=2) l
      (by decide) (by decide) (by decide)
    have dis' : Disjoint {x | x∈q.support} {x | x∈p.reverse.support} := by simpa using dis.symm
    exact sep.not_crosses q p.reverse dis' a₀ a₁ a₂ pointPos (by linarith [wide.start])
      (by linarith [wide.next]) low (by linarith)

theorem fourth_forbidden_of_trace {V : Set Site} [Finite V] (A : Anchors V)
    {φ : Vertex V → ℂ} (sep : TraceSeparated φ) {m : Mid} (h : A.Good m)
    {z : Triple} (wide : SC.Wide z)
    (pos : ∀ j : Fin 3, φ (A.vertex j)=direction (![0,z 0,z 1] j))
    (pointPos : φ (middleVertex h.1)=direction (z 2))
    (ξ : LoopFibre (graph V) (namedMarks A.vertex (middleVertex h.1))) :
    (A.geometry h).label ξ≠1 :=
  side_forbidden_of_trace A sep h wide (show SC.OpenArc z 0 (z 2) from
    Or.inr (Or.inr ⟨rfl,wide.ordered⟩)) pos pointPos ξ

def fourColorEquiv {V : Set Site} [Finite V] (dom : Domain V) (A : Anchors V)
    {m : Mid} (h : A.Good m) :
    (V → ZMod 2) ≃ LoopFibre (graph V) (namedMarks A.vertex (middleVertex h.1)) := by
  let r := Classical.choose (global_route dom (A.active 0) (A.active 1))
  let s := Classical.choose (global_route dom (A.active 2) h.1)
  have path₀ := Classical.choose_spec (global_route dom (A.active 0) (A.active 1))
  have path₁ := Classical.choose_spec (global_route dom (A.active 2) h.1)
  refine (colorEvenEquiv dom).trans (toggleEquiv (graph V) (routeWire r + routeWire s) ?_)
  rw [zero_add,HalfGraph.boundary_add,path₀.boundary_wire,path₁.boundary_wire]
  rfl

theorem side_of_trace {V : Set Site} [Finite V] (dom : Domain V) (A : Anchors V)
    {φ : Vertex V → ℂ} (sep : TraceSeparated φ) {m : Mid} (h : A.Good m)
    {z : Triple} (wide : SC.Wide z) {t : ℝ} {i : ℕ} (arc : SC.OpenArc z i t)
    (pos : ∀ j : Fin 3, φ (A.vertex j)=direction (![0,z 0,z 1] j))
    (pointPos : φ (middleVertex h.1)=direction t) :
    ∃ r : ℝ, A.F (point m) = SC.side i r := by
  have bound : i<3 := by rcases arc with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  let j : Fin 3 := ⟨i,bound⟩
  have eq : (⟨i%3,Nat.mod_lt _ (by decide)⟩ : Fin 3)=j :=
    Fin.ext (Nat.mod_eq_of_lt bound)
  exact F_side_of_forbidden A h (fourColorEquiv dom A h) j
    (fun ξ => eq ▸ side_forbidden_of_trace A sep h wide arc pos pointPos ξ)

#print axioms TraceSeparated.not_crosses
#print axioms four_match_disjoint
#print axioms side_of_trace
#print axioms fourth_forbidden_of_trace

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
