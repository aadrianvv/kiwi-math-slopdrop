import KiwiLean.R412.SearchChartIncidence

/-! Local geodesic tests transport to the actual compiled input. The
word-order part is the full occurrence-wise comparison (rather than a
false equality of finite-set traversals). The forest pin type need not be
the same in the source and target schemes. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 650000
open Finset
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Adaptive
variable {X J K I F E B C L M : Type} [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]
  [Fintype E] [Fintype X] [Fintype J] [Fintype K] [Fintype I] [Nonempty I] [Fintype F] [Nonempty F]
  (R : Scheme X J I B L E) (A : Scheme X K F C M E) (i : C ≃ B) (j : L ≃ M)

structure LocalComparison : Prop where
  graph : R.graph=A.graph
  aux : ∀ x,R.aux x ↔ A.aux x
  support : ∀ e,R.support e=A.support e
  chart : StarPlan.Related R.plan A.plan i j
  read : ∀ e,Ruler.SameRead (R.ruler e) (A.ruler e)
  dirs : R.b=A.b
  depth : R.Δ=A.Δ
  unit : R.D=A.D

variable {R A i j} (G : LocalComparison R A i j)
include G
theorem LocalComparison.pull (H : A.LocalTests) : R.LocalTests := by
  let P := G.chart
  have hh : R.sheet.D=A.sheet.D := congrArg Nat.cast G.unit
  have read : ∀ e,Ruler.SameRead (R.sheet.ruler e) (A.sheet.ruler e) := G.read
  have support : ∀ e,R.sheet.support e=A.sheet.support e := G.support
  have radius : R.radius=A.radius := by simp only [Scheme.radius,G.depth,G.unit]
  have radial (e : E) (x : X) : R.sheet.radial e x=A.sheet.radial e x := by
    simp only [Sheet.radial,hh,(read e).radial,(read e).right]
  refine {
    gates := P.pull_gates read H.gates
    auxiliary := P.pull_aux read G.aux H.auxiliary
    sides := P.pull_sides hh read H.sides
    paths := fun x y => ?_
    allowance := ?_
    connected := G.graph.symm ▸ H.connected
    incidence := P.pull_incidence read support H.incidence
    situated := fun e => P.pull_situated read support e (H.situated e)
    flats := ?_
    delta := G.depth.symm ▸ H.delta
    unit := G.unit.symm ▸ H.unit
    norm := fun e => (G.read e).norm.trans ((H.norm e).trans (congrArg (fun t : ℕ => 1000000*(t:ℝ)) G.depth.symm))
    near := ?_
    coarse := ?_
    paired := ?_
  }
  · obtain ⟨p,hp⟩ := H.paths x y
    obtain ⟨k,hk⟩ := (Route.renamed j).surjective p
    change Route.rename j k=p at hk
    exact ⟨k,(P.path x y k).mpr (hk.symm ▸ hp)⟩
  · rw [Fintype.card_congr j,G.dirs]; exact H.allowance
  · intro e x y h
    rw [radial,radial]
    exact H.flats e x y ((read e).tie ▸ h)
  · intro x z h
    apply (P.together_iff read x z).mpr
    apply H.near x z
    rwa [←G.graph,←radius]
  · intro x z h e hx hz
    rw [G.graph,radius] at h
    rw [(G.read e).radial,G.graph]
    exact H.coarse _ _ h e ((G.support e) ▸ hx) ((G.support e) ▸ hz)
  intro x z h e hx hz
  rw [(G.read e).paired]
  exact H.paired _ _ (G.graph ▸ h) e ((G.support e) ▸ hx) ((G.support e) ▸ hz)

#print axioms LocalComparison.pull
end KiwiLean.R412.Routing.Scheme
